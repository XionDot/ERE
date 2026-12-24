"""Decompile many functions of a real program: crashes, time, does the C compile, what is incomplete. decreal.py FILE N [seed]"""
import sys,subprocess,random,collections,re,os,time,concurrent.futures as cf
f,N=sys.argv[1],int(sys.argv[2]); E=__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','target','release','ere'); os.environ.update(ERE_NO_LOG='1',ERE_HOME='/tmp/none')
o=subprocess.run([E,'functions',f,'--json','--limit','200000'],capture_output=True,text=True).stdout
A=[int(x,16) if x.startswith('0x') else int(x) for x in re.findall(r'"(?:address|start)":"?(0x[0-9a-f]+|\d+)',o)]
if not A: A=[int(x,16) for x in re.findall(r'^(0x[0-9a-f]+)',subprocess.run([E,'functions',f,'--limit','200000'],capture_output=True,text=True).stdout,re.M)]
R=random.Random(int(sys.argv[3]) if len(sys.argv)>3 else 1); R.shuffle(A); A=A[:N]; W='/tmp/real'; os.makedirs(W,exist_ok=True)
def one(a):
    t=time.time()
    try: p=subprocess.run([E,'decompile',f,hex(a)],capture_output=True,text=True,timeout=20)
    except subprocess.TimeoutExpired: return a,'too slow',20
    t=time.time()-t
    if 'panicked' in p.stderr: return a,'PANIC '+re.search(r'panicked at ([^\n]*)',p.stderr)[1],t
    if p.returncode: return a,'failed '+p.stderr.strip()[:70],t
    c=f'{W}/{a:x}.c'; open(c,'w').write(p.stdout)
    q=subprocess.run(['gcc','-w','-fsyntax-only',c],capture_output=True,text=True)
    if q.returncode: return a,'no compile: '+re.search(r'error: (.*)',q.stderr)[1][:80],t
    g=re.findall(r'// not translated: (.*)',p.stdout)
    return a,('gap: '+re.sub(r'sub_[0-9a-f]+','sub_X',g[0])[:60] if g else 'ok'),t
with cf.ThreadPoolExecutor(2) as ex: L=list(ex.map(one,A))
c=collections.Counter(re.sub(r'0x[0-9a-f]+|data_[0-9a-f]+|sub_[0-9a-f]+','X',x[1]) for x in L); ts=sorted(x[2] for x in L)
print(os.path.basename(f),len(L),'functions; median %.0f ms, slowest %.0f ms'%(ts[len(ts)//2]*1000,ts[-1]*1000))
for k,v in c.most_common(12): print('  ',v,k,' e.g.',hex(next(x[0] for x in L if re.sub(r'0x[0-9a-f]+|data_[0-9a-f]+|sub_[0-9a-f]+','X',x[1])==k)))
