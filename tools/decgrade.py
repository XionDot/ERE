"""Grade the decompiler: random C -> machine code -> C again -> compile here -> run beside the original.
usage: decgrade.py ARCH SEED N [opts] ; ARCH x64 uses gcc and clang natively, others use the cross compiler."""
import sys,re,random,subprocess,ctypes,collections,os,concurrent.futures as cf
arch,seed,N=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); opts=sys.argv[4].split(',') if len(sys.argv)>4 else ['-O0','-O1','-O2','-Os']; verbose='-v' in sys.argv
os.environ.update(ERE_NO_LOG='1',ERE_HOME='/tmp/none'); E=__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','target','release','ere'); W='/tmp/dec'; os.makedirs(W,exist_ok=True)
src=open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'cross.py')).read(); a=src.index("src=open("); b=src.index("tot=0")
sys.argv=['x',arch,str(seed),str(N)]; ns={}; pre="import sys,re,random,subprocess,ctypes,collections,os,importlib.util,struct\narch,seed,N=sys.argv[1].split(','),int(sys.argv[2]),int(sys.argv[3]); opts=[]\n"
g={'__file__':__file__}; exec(pre+src[a:b],g); T,TG,sig,lib,CT,c,conv,R0=g['T'],g['TG'],g['sig'],g['lib'],g['CT'],g['c'],g['conv'],g['R']
code=open(c).read().replace('static inline','static inline __attribute__((always_inline))'); c=f'{W}/{arch}{seed}.c'; open(c,'w').write(code)
def one(so,i):
    try: p=subprocess.run([E,'decompile',so,f'f{i}'],capture_output=True,text=True,timeout=20)
    except subprocess.TimeoutExpired: return 'too slow',None
    if p.returncode: return 'failed: '+(p.stderr.strip().splitlines() or ['?'])[-1][:100],None
    if '// not translated' in p.stdout: return 'incomplete: '+re.search(r'// not translated: (.*)',p.stdout)[1][:60],p.stdout
    f=f'{so}.f{i}.c'; o=f'{so}.f{i}.so'; open(f,'w').write(p.stdout)
    q=subprocess.run(['gcc','-O1','-fwrapv','-fno-strict-aliasing','-ffp-contract=off','-w','-shared','-fPIC','-o',o,f,'-lm'],capture_output=True,text=True)
    if q.returncode: return 'does not compile: '+(re.search(r'error: (.*)',q.stderr) or [0,'?'])[1][:80],p.stdout
    return None,o
runner='''
import ctypes,sys,json,signal
signal.alarm(10)
so,fn,ty,cases=json.loads(sys.stdin.read()); f=getattr(ctypes.CDLL(so),fn); f.restype=ctypes.c_uint64; f.argtypes=[getattr(ctypes,'c_'+t[:-2]) for t in ty]+[ctypes.c_void_p]
for v,m in cases:
    b=ctypes.create_string_buffer(bytes.fromhex(m),32); r=f(*v,b); print(r,b.raw.hex(),flush=True)
'''
import json
for o in opts:
    for cc in ([['gcc'],['clang']] if arch=='x64' else [['python3','-m','ziglang','cc','-target',*TG[arch],'-fno-sanitize=all','-g0']]):
        so=f'{W}/{arch}{seed}{cc[0]}{o}.so'; p=subprocess.run([*cc,o,'-shared','-fPIC','-w','-fno-strict-aliasing','-fwrapv','-ffp-contract=off','-o',so,c],capture_output=True,text=True)
        if p.returncode: print('compile',p.stderr[:200]); continue
        t=collections.Counter(); why=collections.Counter(); bad=[]; R=random.Random(seed)
        with cf.ThreadPoolExecutor(2) as ex: res=list(ex.map(lambda i: one(so,i),range(N)))
        for i,(e,x) in enumerate(res):
            if e: t[e.split(':')[0]]+=1; why[e]+=1; bad.append((i,e)); continue
            cs=[]
            for _ in range(8):
                v=[conv(sig[i][k],R.choice([0,1,2,2**64-1,R.getrandbits(64),R.getrandbits(8),R.getrandbits(16)])) for k in range(3)]; cs.append((v,bytes(R.randrange(256) for _ in range(32))))
            q=subprocess.run([sys.executable,'-c',runner],input=json.dumps([x,f'f{i}',sig[i],[(v,m.hex()) for v,m in cs]]),capture_output=True,text=True); out=q.stdout.splitlines()
            f=getattr(lib,f'f{i}'); f.restype=ctypes.c_uint64; f.argtypes=[CT[y] for y in sig[i]]+[ctypes.c_void_p]; ok=len(out)==8
            for (v,m),l in zip(cs,out):
                b=ctypes.create_string_buffer(m,32); r=f(*v,b); rr,mm=l.split(' '); ok&= int(rr)==r and mm==b.raw.hex()
            t['right' if ok else 'WRONG']+=1
            if not ok: bad.append((i,'wrong' if len(out)==8 else 'crashed'))
        print(f"{arch} {'zig' if len(cc)>1 else cc[0]:6}{o:4}",dict(t),dict(why.most_common(3)) if why else '', [b for b in bad if b[1] in('wrong','crashed')][:8],flush=True)
