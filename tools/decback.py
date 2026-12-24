"""Grade the decompiler on any processor: random C -> machine code for ARCH -> C again -> machine code for ARCH,
then run the first and the second in the sandbox on the same inputs. usage: decback.py ARCH[,ARCH] SEED N [opts]"""
import sys,re,random,subprocess,collections,os,concurrent.futures as cf
archs,seed,N=sys.argv[1].split(','),int(sys.argv[2]),int(sys.argv[3]); opts=sys.argv[4].split(',') if len(sys.argv)>4 and sys.argv[4]!='--deep' else ['-O0','-O1','-O2','-Os']
DEEP=['--deep'] if '--deep' in sys.argv else []
os.environ.update(ERE_NO_LOG='1',ERE_HOME='/tmp/none'); E=__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','target','release','ere'); W='/tmp/back'; os.makedirs(W,exist_ok=True)
src=open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'cross.py')).read(); a=src.index("src=open("); b=src.index("tot=0"); sys.argv=['x','arm64',str(seed),str(N)]
g={'__file__':__file__}; exec("import sys,re,random,subprocess,ctypes,collections,os,importlib.util,struct\narch,seed,N=sys.argv[1].split(','),int(sys.argv[2]),int(sys.argv[3]); opts=[]\n"+src[a:b],g)
TG,sig,c,conv=g['TG'],g['sig'],g['c'],g['conv']; TG['x86']=['x86-linux-musl']; TG['win32']=['x86-windows-gnu']; TG['win64']=['x86_64-windows-gnu']; TG['x64']=['x86_64-linux-musl']
code=open(c).read().replace('static inline','static inline __attribute__((always_inline))'); c=f'{W}/{"_".join(archs)}{seed}.c'; open(c,'w').write(code)
def cc(ar,o,out,f): 
    win=ar.startswith('win'); return subprocess.run(['python3','-m','ziglang','cc','-target',TG[ar][0],*TG[ar][1:],o,'-shared',*([] if win else ['-fPIC']),*(['-Wl,--export-all-symbols'] if win else []),'-w','-g0','-fno-sanitize=all','-fno-strict-aliasing','-fwrapv','-ffp-contract=off','-o',out,f],capture_output=True,text=True)
def run(so,i,ls):
    q=subprocess.run([E,'raw',so,f'f{i}'],input='\n'.join(ls)+'\n',capture_output=True,text=True); o=q.stdout.splitlines(); return o if len(o)==len(ls) else ['?'+(q.stderr.strip()[-100:] or 'died')]*len(ls)
for ar in archs:
    for o in opts:
        so=f'{W}/{ar}{seed}{o}.so'; p=cc(ar,o,so,c)
        if p.returncode: print(ar,o,'compile failed',p.stderr[:300]); continue
        def one(i):
            try: p=subprocess.run([E,'decompile',so,f'f{i}',*DEEP],capture_output=True,text=True,timeout=20)
            except subprocess.TimeoutExpired: return 'too slow',None
            if p.returncode: return 'failed: '+(p.stderr.strip().splitlines() or ['?'])[-1][:100],None
            if '// not translated' in p.stdout: return 'incomplete: '+re.search(r'// not translated: (.*)',p.stdout)[1][:60],p.stdout
            f=f'{so}.f{i}.c'; x=f'{so}.f{i}.so'; open(f,'w').write(p.stdout); q=cc(ar,'-O1',x,f)
            if q.returncode: return 'does not compile: '+(re.search(r'error: (.*)',q.stderr) or [0,q.stderr[:80]])[1][:80],p.stdout
            R=random.Random(seed*100+i); ls=[]
            for _ in range(8):
                v=[conv(sig[i][k],R.choice([0,1,2,2**64-1,R.getrandbits(64),R.getrandbits(8),R.getrandbits(16)])) for k in range(3)]
                ls.append(','.join(('w:%x'%(x_&(2**64-1)) if sig[i][k].endswith('64_t') else str(x_-2**32 if ar=='riscv64' and sig[i][k]=='uint32_t' and x_>>31 else x_)) for k,x_ in enumerate(v))+',b:'+bytes(R.randrange(256) for _ in range(32)).hex())
            A,B=run(so,i,ls),run(x,i,ls)
            if any(l[:1] in '!?' for l in A): return 'original stopped: '+[l for l in A if l[:1] in '!?'][0][:60],None
            strip=lambda l:[y for k,y in enumerate(l.split(' ')) if k!=1]
            if any('library function' in l for l in B): return 'calls a helper',None
            if any(l[:1] in '!?' for l in B): return 'WRONG: stopped '+[l for l in B if l[:1] in '!?'][0][:50],None
            return (None,x) if [strip(l) for l in A]==[strip(l) for l in B] else ('WRONG',None)
        with cf.ThreadPoolExecutor(2) as ex: res=list(ex.map(one,range(N)))
        t=collections.Counter('right' if e is None else e.split(':')[0] for e,_ in res); why=collections.Counter(e for e,_ in res if e and ':' in e)
        print(f'{ar:8}{o:4}',dict(t),dict(why.most_common(3)) if why else '',[i for i,(e,_) in enumerate(res) if e and e.startswith('WRONG')][:12],flush=True)
