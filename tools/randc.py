import random,sys,subprocess,os,collections,ctypes,importlib.util
sys.argv=[sys.argv[0],'x']+sys.argv[1:]
spec=importlib.util.spec_from_file_location('cpu',__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'cpu.py')); cpu=importlib.util.module_from_spec(spec); spec.loader.exec_module(cpu)
T=['int8_t','uint8_t','int16_t','uint16_t','int32_t','uint32_t','int64_t','uint64_t']
def gen(R,i):
    vs=['a','b','c']; n=[0]
    def ex(d):
        k=R.random()
        if d<=0 or k<.2: return R.choice(vs) if R.random()<.7 else str(R.choice([0,1,2,3,7,8,15,16,31,63,100,127,128,255,256,1000,32767,65535,65536,0x7fffffff]))+R.choice(['','u','ll','ull'])
        x,y=ex(d-1),ex(d-1); o=R.choice(['+','-','*','&','|','^','+','-','<<','>>','/','%','<','>','==','<=','?','cast','~','rot','p','bs','pop','ctz','abs','min'])
        t=R.choice(T)
        if o in('<<','>>'): return f'(({t})({x}) {o} (({y})&{ {"8":7,"16":15}.get(t.strip("uint_"),31)}))' if o=='>>' else f'((u{t.lstrip("u")})({x}) {o} (({y})&7))'
        if o in '/%': return f'((uint64_t)({x}) {o} (((uint32_t)({y}))|1))' if R.random()<.6 else f'((int64_t)(int32_t)({x}) {o} (((int8_t)({y}))|1))'
        if o=='?': return f'(({ex(d-1)}) > ({x}) ? (int64_t)({y}) : (int64_t)({ex(d-2)}))'
        if o=='cast': return f'(({t})({x}))'
        if o=='~': return f'(~(uint64_t)({x}))'
        if o=='rot': return f'rotl32((uint32_t)({x}),{R.randrange(1,31)})'
        if o=='p': return f'((uint64_t)p[(({x})&31)])'
        if o=='bs': return f'__builtin_bswap{R.choice([32,64])}({x})'
        if o=='pop': return f'__builtin_popcountll({x})'
        if o=='ctz': return f'__builtin_ctzll((uint64_t)({x})|(1ull<<40))'
        if o=='abs': return f'(uint64_t)llabs((int64_t)(int32_t)({x}))'
        if o=='min': return f'((int64_t)({x}) < (int64_t)({y}) ? 1 : 0)'
        return f'((uint64_t)({x}) {o} (uint64_t)({y}))'
    def st(d):
        k=R.random(); v=R.choice(['a','b','c','r'])
        if k<.35 or d<=0: return f'{v} {R.choice(["=","+=","^=","-="])} ({R.choice(T)}){ex(2)};'
        if k<.5: return f'if ({ex(2)} {R.choice(["<",">","==","!="])} ({R.choice(T)}){ex(1)}) {{ {st(d-1)} }} else {{ {st(d-1)} }}'
        if k<.7:
            n[0]+=1; j=f'i{n[0]}'; t=R.choice(T); m=32*1//{'8':1,'16':2,'32':4,'64':8}[t.strip('uint_')]
            return f'for (int {j}=0;{j}<{m};{j}++) {{ (({t}*)p)[{j}] = (({t}*)p)[{j}] {R.choice(["+","-","*","^","&","|"])} ({t})({R.choice(["a","b","7","r",j])}); }}'
        if k<.8:
            n[0]+=1; j=f'i{n[0]}'; return f'for (int {j}=0;{j}<{R.randrange(1,33)};{j}++) {{ r = r*31 + p[{j}&31]; {st(d-2)} }}'
        if k<.88: return 'switch ((unsigned)('+ex(1)+f')&7) {{ '+' '.join(f'case {q}: {st(0)} {R.choice(["break;",""])}' for q in range(6))+' default: r++; }'
        if k<.94:
            return f'{{ double x=(double)(int32_t)({ex(1)}); double y={R.choice(["1.5","0.25","3.0","-7.5"])}; x = x {R.choice("+-*/")} y; if (x < (double)(int32_t){ex(1)}) x = x*0.5+1; r += (int64_t)x; float f=(float)x; r ^= (int32_t)(f*0.125f); }}'
        return f'{{ uint32_t s=0; for (int q=0;q<8;q++) s += ((uint32_t*)p)[q] {R.choice([">>","^","*"])} {R.randrange(1,9)}; r += s; }}'
    body='\n  '.join(st(3) for _ in range(R.randrange(2,7)))
    ta,tb,tc=[R.choice(T) for _ in range(3)]
    return f'uint64_t f{i}({ta} a, {tb} b, {tc} c, uint8_t *restrict p) {{ uint64_t r = 1;\n  {body}\n  return r + (uint64_t)a*3 + b + c; }}\n'
seed=int(sys.argv[2]); N=int(sys.argv[3]); tot=collections.Counter(); R=random.Random(seed)
src='#include <stdint.h>\n#include <stdlib.h>\nstatic inline uint32_t rotl32(uint32_t x,int n){return x<<n|x>>(32-n);}\n'+''.join(gen(R,i) for i in range(N)); open(f'/tmp/cpu/r{seed}.c','w').write(src)
for cc in (['gcc','-O0'],['gcc','-O2'],['gcc','-O3'],['gcc','-Os'],['clang','-O2'],['clang','-O3'],['gcc','-O3','-msse4.2','-mbmi2','-mbmi','-mpopcnt','-mlzcnt']):
    so=f'/tmp/cpu/r{seed}{"".join(cc)}.so'; subprocess.run([*cc,'-shared','-fPIC','-w','-fno-strict-aliasing','-fwrapv','-o',so,f'/tmp/cpu/r{seed}.c'],check=True)
    t=collections.Counter()
    for i in range(N):
        cs=[(random.choice([0,1,2,2**64-1,random.getrandbits(64),random.getrandbits(8)]),random.getrandbits(64),random.getrandbits(random.choice([4,16,64])),cpu.rb(32)) for _ in range(12)]
        bad=cpu.grade(so,f'f{i}','u64',cs,t)
        if bad and len(bad[0])>2 and tot['shown']<4: tot['shown']+=1; print(cc,f'f{i}',bad[0])
    print(' '.join(cc),dict(t))
