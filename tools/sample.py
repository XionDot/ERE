# a sample of functions of FILE, checked by ENGINE: sam.py ENGINE FILE N SEED
import sys,subprocess,json,random,re,collections,os,time,concurrent.futures as cf
E,F,N,S=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]); os.environ.update(ERE_NO_LOG='1',ERE_HOME='/tmp/none')
fs=json.loads(subprocess.run([E,'functions',F,'--json'],capture_output=True,text=True).stdout)['functions']; random.Random(S).shuffle(fs); fs=fs[:N]
def one(f):
    t=time.time()
    try: r=subprocess.run([E,'decompile',F,f['address'],'--check'],capture_output=True,text=True,timeout=60)
    except subprocess.TimeoutExpired: return f['address'],'// too slow',60
    return f['address'],(r.stdout or '// '+r.stderr).split('\n')[0],time.time()-t
t=time.time(); R=list(cf.ThreadPoolExecutor(2).map(one,fs)); c=collections.Counter()
for a,h,s in R:
    h=re.sub(r'\d+','N',re.sub(r'0x[0-9a-f]+','X',h)); c['same' if h.startswith('// checked') else h[:120]]+=1
print(round(time.time()-t),'s'); [print(n,h) for h,n in c.most_common(14)]
for a,h,s in R:
    if "DIFF" in h or s>20 or "checked" not in h or "function sub_" in h: print(a,h[:230],round(s,1))
