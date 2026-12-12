"""Exact checks of finite examples. No floating point, solver, or entropy package."""
from random import Random
from collections import Counter
from fractions import Fraction as F
from math import prod
from itertools import permutations
rng=Random(23491)
def e(seq):
    a=Counter(seq)
    N=sum(a.values())
    return F(N**N,prod(x**x for x in a.values())) # 2^(N H)
def E(*cols):
    return e(zip(*cols))
def dot(u,v): return bin(u&v).count("1")%2
r=[None,F(0),F(1,3),F(5,13)]
f=[None,1,2]
for i in range(3,9): f.append(3*f[i-1]-f[i-2])
for i in range(4,9):
    z=r[i-3]
    r.append((51-6*z)/(131-16*z))
assert r[4:8]==[F(51,131),F(147,377),F(211,541),F(1275,3269)]
for d in range(2,7):
    m=2**d-1
    indices=range(1,m+1)
    trials=0
    for test in range(16):
        l=2+test%4
        n=1<<l
        X=[rng.randrange(n) for i in range(7+test%8)]
        T=[rng.randrange(min(n,1+(test%6))) for _ in range(n)]
        dirs=[[rng.randrange(n) for _ in range(n)] for i in range(d)]
        def offset(s,x):
            if test<4: return x if dot(s,test) else 0
            u=0
            for i in range(d):
                if s>>i&1: u^=dirs[i][T[x] if test<10 else x]
            return u
        U={s:[offset(s,x) for x in X] for s in indices}
        Y={s:[u^x for u,x in zip(U[s],X)] for s in indices}
        A={s:e(Y[s]) for s in indices}
        h=e(X)
        P=prod(A.values())
        assert P**r[d].denominator>=h**(m*r[d].numerator)
        if h>1 and d>=3: assert P**r[d].denominator>h**(m*r[d].numerator)
        # Hyperplanes occur equally often in a uniform ordered basis.
        # The outside representative is immaterial once the plane is known.
        ud=E(*U.values())
        pv=F(1)
        for z in indices:
            s=next(t for t in indices if dot(z,t))
            pv*=E(Y[s],*(U[t] for t in indices if not dot(z,t)))
        assert h**((2*f[d]-1)*m)*pv<=ud**(f[d]*m)*P**f[d+1]
        if d==3:
            B=h/ud
            assert P>=B**7 and P**13>=(h**5*B**2)**7 and P**50>=(h*B)**(19*7)
            for b,c,t in permutations(indices,3):
                if b^c==t: continue
                assert h**9*E(U[b],U[c],Y[t])<=ud**5*A[b]*A[b^c]*A[c]**3*(
                    A[t]*A[t^c]*A[t^b]*A[t^b^c])**2
                trials+=1
    print('d',d,'r',str(r[d]),'laws',16,'ordered triple checks',trials)
print('PASS')
