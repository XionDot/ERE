"""Grade the sandbox on other processors: random C functions compiled for each, run in the sandbox,
compared with the same source running natively on this CPU. usage: cross.py ARCH[,ARCH] SEED N [opts]"""
import sys,re,random,subprocess,ctypes,collections,os,importlib.util,struct
arch,seed,N=sys.argv[1].split(','),int(sys.argv[2]),int(sys.argv[3]); opts=sys.argv[4].split(',') if len(sys.argv)>4 else ['-O0','-O2','-O3','-Os']
src=open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'randc.py')).read(); a=src.index("T=['int8_t'"); b=src.index("seed=int("); exec(src[a:b])
E=__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','target','release','ere'); W='/tmp/cross'; os.makedirs(W,exist_ok=True); os.environ.update(ERE_NO_LOG='1')
TG={'arm64':['aarch64-linux-musl'],'riscv64':['riscv64-linux-musl'],'riscv32':['riscv32-linux-musl'],'arm':['arm-linux-musleabihf','-marm'],'thumb':['arm-linux-musleabihf','-mthumb'],'armsoft':['arm-linux-musleabi','-mthumb'],'mips':['mips-linux-musleabihf'],'mipsel':['mipsel-linux-musleabihf'],'ppc':['powerpc-linux-musleabihf'],'ppc64le':['powerpc64le-linux-musl'],'ppc64':['powerpc64-linux-musl'],'x86':['x86-linux-musl'],'x64':['x86_64-linux-musl']}
R=random.Random(seed)
code='#include <stdint.h>\n#include <stdlib.h>\nstatic inline uint32_t rotl32(uint32_t x,int n){return x<<n|x>>(32-n);}\n'+''.join(gen(R,i) for i in range(N))
# Read and write the buffer low byte first on every machine.
code=re.sub(r"\(\((u?int\d+_t)\*\)p\)\[(\w+)\] = (.*?); \}",lambda m:f"s_{m[1]}(p,{m[2]},{m[3]}); }}",code)
code=re.sub(r"\(\((u?int\d+_t)\*\)p\)\[(\w+)\]",r"g_\1(p,\2)",code)
hd='#include <string.h>\n#if __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__\n#define SW(n,v) __builtin_bswap##n(v)\n#else\n#define SW(n,v) (v)\n#endif\n#define __builtin_bswap8(v) (v)\n'+''.join(f"static inline {u}int{n}_t g_{u}int{n}_t(uint8_t*p,int j){{uint{n}_t v;memcpy(&v,p+j*{n//8},{n//8});return SW({n},v);}}\nstatic inline void s_{u}int{n}_t(uint8_t*p,int j,uint{n}_t v){{v=SW({n},v);memcpy(p+j*{n//8},&v,{n//8});}}\n" for n in (8,16,32,64) for u in ("","u"))
code=code.replace("static inline uint32_t rotl32",hd+"static inline uint32_t rotl32",1)
# x86 turns an out-of-range float into the most negative number and others clamp: keep them in range.
code=code.replace('r += (int64_t)x;','r += (int64_t)(x > 9e15 || x < -9e15 ? 0 : x);').replace('r ^= (int32_t)(f*0.125f);','r ^= (int32_t)(f*0.125f > 1e9f || f*0.125f < -1e9f ? 0 : f*0.125f);')
c=f'{W}/r{seed}.c'; open(c,'w').write(code)
sig=[re.search(rf'f{i}\((\w+) a, (\w+) b, (\w+) c',code).groups() for i in range(N)]
big=any(a in('mips','ppc','ppc64') for a in arch)
nat=f'{W}/n{seed}.so'; subprocess.run(['clang','-O1','-shared','-fPIC','-w','-fno-strict-aliasing','-fwrapv','-ffp-contract=off','-o',nat,c],check=True); lib=ctypes.CDLL(nat)
def conv(t,v): n=int(t.strip('uint_')); v&=2**n-1; return v-2**n if t[0]=='i' and v>>(n-1) else v
CT={t:getattr(ctypes,'c_'+t[:-2]) for t in T}
tot=0
for ar in arch:
    for o in opts:
        so=f'{W}/{ar}{seed}{o}.so'; p=subprocess.run(['python3','-m','ziglang','cc','-target',TG[ar][0],*TG[ar][1:],o,'-shared','-fPIC','-w','-g0','-fno-sanitize=all','-fno-strict-aliasing','-fwrapv','-ffp-contract=off','-o',so,c],capture_output=True,text=True)
        if p.returncode: print(ar,o,'compile failed',p.stderr[:300]); continue
        t=collections.Counter(); why=collections.Counter(); R2=random.Random(seed*7)
        for i in range(N):
            ty=sig[i]; cs=[]
            for _ in range(8):
                v=[conv(ty[k],R2.choice([0,1,2,2**64-1,R2.getrandbits(64),R2.getrandbits(8),R2.getrandbits(16)])) for k in range(3)]
                cs.append((v,bytes(R2.randrange(256) for _ in range(32))))
            ls=[','.join(('w:%x'%(x&(2**64-1)) if ty[k].endswith('64_t') else str(x-2**32 if ar=='riscv64' and ty[k]=='uint32_t' and x>>31 else x)) for k,x in enumerate(v))+',b:'+m.hex() for v,m in cs]
            q=subprocess.run([E,'raw',so,f'f{i}'],input='\n'.join(ls)+'\n',capture_output=True,text=True)
            out=q.stdout.splitlines() if q.returncode==0 else ['?'+q.stderr.strip()[:90]]*8
            if len(out)<8: out=['?died '+q.stderr.strip()[-120:]]*8
            f=getattr(lib,f'f{i}'); f.restype=ctypes.c_uint64; f.argtypes=[CT[x] for x in ty]+[ctypes.c_void_p]
            for (v,m),l in zip(cs,out):
                if l[:1] in '!?': t['stopped']+=1; why[re.sub(r' at 0x[0-9a-f]+','',l)[:90]]+=1; continue
                b=ctypes.create_string_buffer(m,32); r=f(*v,b); g=l.split(' ')
                ok=int(g[0],16)==r and g[2]==b.raw.hex(); t['same' if ok else 'DIFFERENT']+=1
                if not ok and tot<6: tot+=1; print('  ',ar,o,f'f{i}',ty,v,'got',g[0],'want %x'%r, 'memory differs' if g[2]!=b.raw.hex() else '')
        print(f'{ar:9}{o:4}',dict(t),why.most_common(4) if why else '')
