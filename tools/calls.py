"""How functions hand values to each other: random C full of calls with whole numbers, floats, 64-bit values and
pointers in every mix -> machine code -> C -> checked against the original. usage: calls.py ARCH[,ARCH] SEED N [opts]"""
import sys,random,subprocess,collections,os,re,concurrent.futures as cf
archs,seed,N=sys.argv[1].split(','),int(sys.argv[2]),int(sys.argv[3]); opts=(sys.argv[4] if len(sys.argv)>4 else '-O1,-O2,-Os').split(',')
E=os.environ.get('ERE_BIN',__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','target','release','ere')); W='/tmp/calls'; os.makedirs(W,exist_ok=True); os.environ.update(ERE_NO_LOG='1',ERE_HOME='/tmp/none')
TG={'x64':'x86_64-linux-gnu','arm64':'aarch64-linux-gnu','arm':'arm-linux-gnueabihf','armsf':'arm-linux-gnueabi','riscv64':'riscv64-linux-gnu','x86':'x86-linux-gnu','win64':'x86_64-windows-gnu','win32':'x86-windows-gnu','mips':'mips-linux-gnueabihf','mipsel':'mipsel-linux-gnueabihf','ppc':'powerpc-linux-musleabihf','mac64':'aarch64-macos','macx':'x86_64-macos','gcc64':'','gcc32':''}
R=random.Random(seed); T=['int','unsigned','long long','double','float','int','double','unsigned char','short','int*']
def params(n): return [R.choice(T) for _ in range(n)]
FL=('double','float')
def num(ps,d=0):
    """an expression over the parameters, and whether it is a float"""
    k=R.random()
    if d>2 or k<.4:
        if R.random()>.85: c=R.choice(['3','7','-2','2.5','0.5','100']); return c,'.' in c
        i=R.randrange(len(ps)); t=ps[i]; return (f'a{i}[{R.randrange(4)}]' if t=='int*' else f'a{i}'),t in FL
    if k<.5: t=R.choice(["int","unsigned","float","double","long long"]); return '('+to(t,num(ps,d+1))+'/8)',t in FL
    a,b=num(ps,d+1),num(ps,d+1); return f'({a[0]} {R.choice("+-*")} {b[0]})',a[1] or b[1]
def to(t,x):
    e,fl=x
    if t in FL or not fl: return f'({t})({e})'
    return f'({t})lim{"u" if t.startswith("unsigned") else ""}({e})'  # a float too large for a whole number has no one answer
sigs=[(R.choice(['int','unsigned','long long','double','float','double','int']),params(R.randint(1,R.choice([3,5,8])))) for _ in range(2*N)]
def call(j,ps):
    r,q=sigs[j]; a=[]
    for t in q:
        if t=='int*': c=[f'a{i}' for i,x in enumerate(ps) if x=='int*']; a.append(R.choice(c) if c else 'glob')
        else: a.append(to(t,num(ps,1)))
    return f'{"h" if j<N else "f"}{j if j<N else j-N}({", ".join(a)})'
s=['int glob[8]={1,-2,3,4,5,60,7,8};','static inline __attribute__((always_inline)) double lim(double x) { return x > 1000 ? 1000 : x > -1000 ? x : -1000; }','static inline __attribute__((always_inline)) double limu(double x) { return x > 200 ? 200 : x > 0 ? x : 0; }']
def head(j): r,q=sigs[j]; return ('static __attribute__((noinline)) ' if j<N else '')+f'{r} {"h" if j<N else "f"}{j if j<N else j-N}('+', '.join(f'{t} a{i}' for i,t in enumerate(q))+')'
for j in range(2*N):
    r,ps=sigs[j]; b=[]
    if j<N: b.append(f'  return {to(r,num(ps))};')
    else:
        k=R.randrange(3)
        def c(t,extra=None):
            q=R.randrange(0,N); e=(call(q,ps),sigs[q][0] in FL)
            if extra: e=(f'{e[0]} + {extra[0]}',e[1] or extra[1])
            return to(t,e)
        # A call whose result is handed straight on, so that it can become a jump.
        same=[q for q in range(N) if sigs[q][0]==r]
        if k==0 and same: b.append(f'  return {call(R.choice(same),ps)};')
        elif k<2: b.append(f'  if ({num(ps,1)[0]} > {num(ps,1)[0]}) return {c(r)};'); b.append(f'  return {c(r,num(ps,1))};')
        else: b.append(f'  double t = {c("double")}; long long u = {c("long long")};'); x=num(ps,1); b.append(f'  return {to(r,("t*2 - u + "+x[0],True))};')
    s.append(head(j)+' {\n'+'\n'.join(b)+'\n}')
f0=f'{W}/{seed}.c'; open(f0,'w').write('\n'.join(s)+'\n')
for ar in archs:
    narrow=ar in('arm','armsf','x86','win32','mips','mipsel','ppc','gcc32'); env=dict(os.environ)
    if narrow: env['CC']=f'python3 -m ziglang cc -target {TG[ar] if ar in("mips","ppc") else "x86-linux-gnu"} -fno-sanitize=all'
    for o in opts:
        so=f'{W}/{ar}{seed}{o}.so'; fl=[o,'-shared','-w','-fwrapv','-ffp-contract=off','-fno-strict-aliasing','-o',so,f0]
        cc=['gcc','-fPIC','-ffreestanding','-nostdlib',*(['-m32'] if ar=='gcc32' else [])] if ar.startswith('gcc') else ['python3','-m','ziglang','cc','-target',TG[ar],'-fno-sanitize=all',*([] if ar.startswith('win') else ['-fPIC']),*(['-Wl,--export-all-symbols'] if ar.startswith('win') else [])]
        p=subprocess.run(cc+fl,capture_output=True,text=True)
        if p.returncode: print(ar,o,'compile failed',p.stderr[:300]); continue
        def one(i):
            try: p=subprocess.run([E,'decompile',so,f'f{i}','--check'],capture_output=True,text=True,timeout=60,env=env)
            except subprocess.TimeoutExpired: return 'too slow'
            t=(p.stdout or p.stderr).splitlines()[0] if (p.stdout or p.stderr) else 'nothing'
            return 'right' if t.startswith('// checked: same') else re.sub(r'\d+ of \d+','N',t.lstrip('/ '))[:110]
        with cf.ThreadPoolExecutor(2) as ex: res=list(ex.map(one,range(N)))
        t=collections.Counter(r if r=='right' else r.split(':')[0][:30] for r in res)
        print(f'{ar:8}{o:4}',dict(t),[(i,r[:100]) for i,r in enumerate(res) if r!='right'][:4],flush=True)
