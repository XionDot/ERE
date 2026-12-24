# Damage files and read them: nothing may crash, hang or use a lot of memory.
import sys,random,subprocess,os,glob,resource,time
E=__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','target','release','ere'); n=int(sys.argv[1]); random.seed(int(sys.argv[2])); files=[f for p in sys.argv[3:] for f in glob.glob(p) if os.path.isfile(f)]
def lim(): resource.setrlimit(resource.RLIMIT_AS,(6<<30,6<<30))
bad={}; slow=0; t0=time.time(); k=0
while k<n:
    f=random.choice(files); b=bytearray(open(f,'rb').read(3<<20)); 
    if len(b)<16: continue
    k+=1
    for _ in range(random.choice([1,2,4,16,64])):
        i=random.randrange(min(len(b),random.choice([64,512,4096,len(b)]))); 
        m=random.random()
        if m<.5: b[i]=random.choice([0,1,0x7f,0x80,0xff,random.randrange(256)])
        elif m<.8: b[i:i+4]=random.choice([b'\xff\xff\xff\xff',b'\0\0\0\0',b'\xff\xff\xff\x7f',b'\0\0\0\x80',os.urandom(4)])
        elif m<.9: del b[i:i+random.randrange(1,64)]
        else: b=b[:max(16,i)]
        if len(b)<20: break
    open('/tmp/fz.bin','wb').write(b); t=time.time()
    try: r=subprocess.run([E,os.environ.get('CMD','identify'),'/tmp/fz.bin'],capture_output=True,preexec_fn=lim,timeout=20)
    except subprocess.TimeoutExpired: bad.setdefault('hang '+f,[]).append(k); os.rename('/tmp/fz.bin','/tmp/fz-hang.bin'); continue
    if time.time()-t>3: slow+=1; os.system('cp /tmp/fz.bin /tmp/fz-slow.bin')
    if r.returncode not in (0,1) or b'panicked' in r.stderr:
        w=r.stderr.decode(errors='replace').split('\n'); w=[x for x in w if 'panicked' in x or 'alloc' in x]; key=(w[0].split('panicked at ')[-1] if w else 'exit %d'%r.returncode); bad.setdefault(key,[]).append(os.path.basename(f)); os.system('cp /tmp/fz.bin "/tmp/fz-%d.bin"'%len(bad))
print(n,'runs',round(time.time()-t0),'s, slow',slow); [print(k,len(v),v[:4]) for k,v in bad.items()]
