"""Exact verification. Python 3 and a C++17 compiler with __int128 suffice."""
from pathlib import Path
from fractions import Fraction as Q
import gzip,os,sys,subprocess,tempfile

def inspect(stream):
    u,v,A,B=map(int,stream.readline().split())
    c=Q(u,v)
    D=2*v*A*B
    seen=set()
    hs=rs=h0=s=d=0
    for line in stream:
        z,a,b=map(int,line.split())
        assert z not in seen
        seen.add(z)
        w=z
        L=0; mask=0
        while w>1:
            w,digit=divmod(w,5)
            mask^=1<<digit
            L+=1
        assert w==1 and L<=12
        h=(32*a*(D//A) if mask==0 else 0)-(D if z==1 else 0)
        r=a*(D//A)-b*(D//B)
        if z==1:r-=(2*v-5*u)*A*B
        if z==5:r-=5*u*A*B
        hs+=h;rs+=r
        h0+=abs(h);s+=2*L*abs(h)
        d+=2*L**2*(abs(h)+abs(r))
    assert len(seen)==117765 and hs==rs==0
    h0,s,d=Q(h0,D),Q(s,D),Q(d,5*D)
    assert h0<Q(1,10**9) and s<Q(1,10**8) and d<Q(1,10**7) and c+d<=Q(9,4)
    x=c+d+5*s+3*s*s
    print('Orbits',len(seen),'nominal coefficient',c)
    print('Approximate h0, s, d',*[f'{float(t):.8g}' for t in (h0,s,d)])
    print('Exact repaired coefficient',x)
    print('Approximate coefficient',float(x))
    return x

def replay(path):
    root=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'reduce'
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3',str(root/'reduce.cpp'),'-o',str(exe)],check=True)
        with gzip.open(path,'rb') as f:
            result=subprocess.run([str(exe)],input=f.read(),stdout=subprocess.PIPE,check=True)
        import io
        return inspect(io.BytesIO(result.stdout))
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    coeff=replay(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('five.gz'))
    goal=Q(97,50)
    assert coeff<=goal<2
    print('PASS exact bound per sum',goal,'and per mean',5*goal)
