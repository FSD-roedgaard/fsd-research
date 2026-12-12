"""Bounded consistency tests. Python 3.9 or later. No external packages."""
from fractions import Fraction as F
from itertools import product
from random import Random

def require(ok):
    if not ok:
        raise ArithmeticError('consistency check failed')

def sign(i):
    return 1 - 2*(i % 2)

def parity(i):
    return bin(i).count('1') % 2

def target(x, m):
    return sum((3 == (x >> (2*i)) & 3) << i for i in range(m))

def walsh(values):
    out=list(values)
    step=1
    while step<len(out):
        for base in range(0,len(out),2*step):
            for i in range(base,base+step):
                a,b=out[i],out[i+step]
                out[i],out[i+step]=a+b,a-b
        step*=2
    return out

rng=Random(29)
total=0
for m,b in ((1,0),(2,1),(3,2),(4,2)):
    n=1<<(2*m)
    masks=range(1<<m)
    for p in (3,4,5,7):
        z=F(1,1<<(p-2))
        require(sum(z**bin(c).count('1') for c in masks)==(1+z)**m)
    for _ in range(12):
        bank=[rng.randrange(1<<b) for _ in range(n)]
        moments=[F(0)]*4
        for c in masks:
            k=rng.randrange(4)
            width=2*m+b
            gates=[(rng.randrange(1<<(width+i+1)),rng.randrange(1<<(width+i+1))) for i in range(k)]
            mask=rng.randrange(1<<(width+k+1))
            def evaluate(v):
                v=2*v+1
                for i,(u,w) in enumerate(gates):
                    v |= (parity(u&v)*parity(w&v))<<(width+1+i)
                return sign(parity(mask&v))
            values=[evaluate(v) for v in range(n<<b)]
            hat=walsh(values)
            require(sum(x!=0 for x in hat)<=4**k)
            require(sum(x*x for x in hat)==len(hat)**2)
            phase=[sign(parity(c&target(x,m))) for x in range(n)]
            direct=sum(phase[x]*values[x+n*bank[x]] for x in range(n))
            graph=0
            for u in range(1<<b):
                t=walsh(phase[x]*sign(parity(u&bank[x])) for x in range(n))
                graph+=sum(t[a]*hat[a+u*n] for a in range(n))
            require(graph==direct*len(hat))
            for j,p in enumerate((3,4,5,7)):
                moments[j]+=F(1,1<<(p-2))**k*abs(F(direct,n))**p
            total+=1
        for s,p in zip(moments,(3,4,5,7)):
            require(s<=(1<<b)*(1+F(1,1<<(p-2)))**m)
print('PASS',total,'mask circuits; Walsh support, graph, Parseval, four exponents, empty-bank equality')
# Deliberately change the model. A stored word selects an uncharged program.
for tr in product(range(4),repeat=3):
    missing=min(set(range(4))-set(tr))
    lookup=[(v==3)^(v==missing) for v in range(4)]
    require(sum(lookup)%2==0)  # Precisely the affine tables on two bits.
    for c in range(8):
        require(sum(lookup[v] for i,v in enumerate(tr) if (c>>i)&1)%2==
                sum(v==3 for i,v in enumerate(tr) if (c>>i)&1)%2)
require(8>4*F(5,4)**3)
print('PASS changed-model negative control: 512 exact answers, 8 > 125/16')

