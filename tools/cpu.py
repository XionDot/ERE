"""Grade the emulator against the real CPU."""
import ctypes, random, struct, subprocess, sys, os, collections, re
E=__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','target','release','ere'); W='/tmp/cpu'; os.makedirs(W,exist_ok=True)
def emu(lib,fn,lines):
    p=subprocess.run([E,'raw',lib,fn],input='\n'.join(lines)+'\n',capture_output=True,text=True)
    return p.stdout.splitlines() if p.returncode==0 else ['?'+p.stderr.strip()]*len(lines)
class Proto:
    pass
def native(lib,fn,ret,args):
    f=getattr(lib,fn); f.restype={'u64':ctypes.c_uint64,'u32':ctypes.c_uint32,'f64':ctypes.c_double,'void':None}[ret]
    c=[];bufs=[]
    for a in args:
        if isinstance(a,(bytes,bytearray)): b=ctypes.create_string_buffer(bytes(a),len(a)) if len(a) else ctypes.create_string_buffer(1); bufs.append((b,len(a))); c.append(ctypes.cast(b,ctypes.c_void_p))
        elif isinstance(a,float): c.append(ctypes.c_double(a))
        else: c.append(ctypes.c_uint64(a&(2**64-1)))
    r=f(*c); 
    return r,[b.raw[:n].hex() for b,n in bufs]
def enc(args): return ','.join('b:'+a.hex() if isinstance(a,(bytes,bytearray)) else 'd:%x'%struct.unpack('<Q',struct.pack('<d',a))[0] if isinstance(a,float) else str(a) for a in args)
def grade(path,fn,ret,cases,tot):
    lib=ctypes.CDLL(path); out=emu(path,fn,[enc(c) for c in cases]); bad=[]
    for c,o in zip(cases,out):
        if o[:1] in '!?': tot['stop '+re.sub(r'0x[0-9a-f]+','X',o[1:80])]+=1; bad.append((c,o)); continue
        r,b=native(lib,fn,ret,c); p=o.split(' ')
        if ret=='f64': v=struct.unpack('<d',struct.pack('<Q',int(p[1],16)))[0]; ok=(v==r and struct.pack('<d',v)==struct.pack('<d',r)) or (v!=v and r!=r)
        else: v=int(p[0],16)&(2**32-1 if ret=='u32' else 2**64-1); ok=ret=='void' or v==r
        ok=ok and p[2:]==[x for x in b]
        tot['same' if ok else 'DIFFERENT']+=1
        if not ok: bad.append((c,o,r,b))
    return bad
random.seed(5); rb=lambda n:bytes(random.randrange(256) for _ in range(n)); txt=lambda n:bytes(random.choice(b'abcab the fox 0123') for _ in range(n))
L='/usr/lib/x86_64-linux-gnu/'
if sys.argv[1]=='libs':
    def go(lib,fn,ret,cases):
        t=collections.Counter(); b=grade(L+lib,fn,ret,cases,t); print(f'{lib:16}{fn:28}{dict(t)}', str(b[0][1:])[:200] if b else '')
    S=[0,1,2,7,15,16,17,31,33,64,100,255,1000,5552,5553,9000]
    go('libz.so.1','adler32','u64',[(random.getrandbits(16)|random.getrandbits(15)<<16,rb(n),n) for n in S])
    go('libz.so.1','crc32','u64',[(random.getrandbits(32),rb(n),n) for n in S])
    go('libz.so.1','crc32_combine','u64',[(random.getrandbits(32),random.getrandbits(32),random.getrandbits(20)) for n in S])
    go('libz.so.1','compressBound','u64',[(random.getrandbits(30),) for n in S])
    def comp(n,g): d=g(n); cap=n*2+200; return (bytes(cap),struct.pack('<Q',cap),d,n,random.randrange(10))
    go('libz.so.1','compress2','u32',[comp(n,g) for n in S for g in (rb,txt)])
    import zlib
    def dec(n): d=txt(n); z=zlib.compress(d); return (bytes(n+10),struct.pack('<Q',n+10),z,len(z))
    go('libz.so.1','uncompress','u32',[dec(n) for n in S])
    go('liblzma.so.5','lzma_crc32','u32',[(rb(n),n,random.getrandbits(32)) for n in S])
    go('liblzma.so.5','lzma_crc64','u64',[(rb(n),n,random.getrandbits(64)) for n in S])
    go('libzstd.so.1','ZSTD_compress','u64',[(bytes(n*2+600),n*2+600,g(n),n,k) for n in S[:-3] for g in (rb,txt) for k in (1,3,9)])
    go('libbz2.so.1.0','BZ2_bzBuffToBuffCompress','u32',[(bytes(n*2+700),struct.pack('<I',n*2+700),txt(n),n,1,0) for n in S[:-3]])
    go('liblz4.so.1','LZ4_compress_default','u32',[(bytes(n*2+100),0,0) and (txt(n)+b'\0',bytes(n*2+100),n,n*2+100) for n in S])
    go('libxxhash.so.0','XXH64','u64',[(rb(n),n,random.getrandbits(64)) for n in S]); go('libxxhash.so.0','XXH32','u32',[(rb(n),n,random.getrandbits(32)) for n in S])
    go('libcrypto.so.3','MD5','void',[(rb(n),n,bytes(16)) for n in S]); go('libcrypto.so.3','SHA256','void',[(rb(n),n,bytes(32)) for n in S]); go('libcrypto.so.3','SHA1','void',[(rb(n),n,bytes(20)) for n in S])
    fl=[0.0,-0.0,1.0,0.5,-2.25,1e10,1e-10,3.7,1e300,float('inf'),float('nan')]+[random.uniform(-50,50) for _ in range(40)]
    for f in ('sin','exp','log','cbrt','tanh','erf','log1p','floor','rint','expm1','atan','lgamma'): go('libm.so.6',f,'f64',[(x,) for x in fl])
    for f in ('pow','fmod','hypot','atan2'): go('libm.so.6',f,'f64',[(x,random.uniform(-5,5)) for x in fl])
