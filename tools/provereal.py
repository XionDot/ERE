"""Prove many functions of a real program. provereal.py FILE N [seed]"""
import sys,subprocess,random,collections,re,os,json,concurrent.futures as cf
f,N=sys.argv[1],int(sys.argv[2]); E=__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','target','release','ere'); os.environ.update(ERE_NO_LOG='1',ERE_HOME='/tmp/none')
A=[int(x['address'],16) for x in json.loads(subprocess.run([E,'functions',f,'--json'],capture_output=True,text=True).stdout)['functions']]
R=random.Random(int(sys.argv[3]) if len(sys.argv)>3 else 1); R.shuffle(A); A=A[:N]
def one(a):
    try: p=subprocess.run([E,'decompile',f,hex(a),'--check'],capture_output=True,text=True,timeout=60)
    except subprocess.TimeoutExpired: return a,'too slow'
    if p.returncode: return a,'failed: '+(p.stderr.strip().splitlines() or ['?'])[-1][:90]
    return a,p.stdout.splitlines()[0][3:]
with cf.ThreadPoolExecutor(2) as ex: L=list(ex.map(one,A))
k=lambda s: 'checked, same' if s.startswith('checked') else 'DIFFERENT' if s.startswith('DIFF') else re.sub(r'0x[0-9a-f]+|sub_[0-9a-f]+','X',s)[:100]
c=collections.Counter(k(x[1]) for x in L); print(os.path.basename(f),len(L))
for n,v in c.most_common(14): print('  ',v,n)
for a,s in L:
    if s.startswith('DIFF'): print('     ',hex(a),s[:200])
