"""Exact tests for the seven-read and affine arguments, Python 3.9+ standard library, run with assertions."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm, prod
from random import Random

def trim():
    t = Q(1,128)
    assert 10**2>7*14
    assert (1-17*t-6*Q(1,16))/8 > Q(3,50)
    assert (1-17*t-42*t*t/Q(3,50))/8 > Q(1,10)
    assert 1-112*t*t > 7*(1+17*t)/8
    assert Q(3,500)>7*t*t
    # Independent enumeration of every set of pairwise-crossing triples.
    triples = [frozenset(v) for v in combinations(range(7),3)]
    def extend(chosen, avail):
        if len(chosen)==7:
            yield chosen
        if len(chosen)+len(avail)<7:
            return
        for i,u in enumerate(avail):
            yield from extend(chosen+[u],[v for v in avail[i+1:] if len(v & u)==1])
    count=0
    for rows in extend([],triples):
        plus = [0]+[127^sum(1<<i for i in s) for s in rows]
        minus = [x^127 for x in plus]
        # Distance-two neighborhoods of either side exclude all but its antipodal class.
        for P,N in [(plus,minus),(minus,plus)]:
            assert set(P)=={x for x in range(128) if all(bin(x^y).count('1')>=3 for y in N)}
        count+=1
    assert count==30
    print('Trimming inequalities PASS, unconstrained triple systems retained',count)

def ranktest(q,d):
    U=list(product(range(q),repeat=d))[1:]
    c=q**d-q**(d-1)-1
    dirs=[(1,k) for k in range(q)]+[(0,1)]
    count=tight=0
    for matrices in product(list(product(range(q),repeat=4)),repeat=d):
        ranks=0
        lines=[0]*len(dirs)
        for v in U:
            a,b,c1,e=((int(j in (0,3))+sum(i*T[j] for i,T in zip(v,matrices)))%q for j in range(4))
            ranks+=(2 if (a*e-b*c1)%q else int(bool(a or b or c1 or e)))
            for j,(x,y) in enumerate(dirs):
                lines[j]+=int(bool((a*x+b*y)%q or (c1*x+e*y)%q))
        assert ranks>=2*c and min(lines)>=c
        count+=1
        tight+=int(ranks==2*c)
    print('q',q,'directions dimension',d,'layouts',count,'whole-space equalities',tight,
          'nonzero subspace tests',count*(1+len(dirs)))

def copies(X,U):
    # Common integer mass N. Each entropy represented as the rational 2^(N H).
    M=len(X)
    mult=lcm(*(u for b,c in combinations(range(1,8),2) for u in Counter((U[x][b],U[x][c]) for x in X).values()))
    N=M*mult
    V=range(1,8)
    def H(items):
        counts=Counter()
        for val,n in items: counts[val]+=n
        assert sum(counts.values())==N
        return Q(N**N,prod(x**x for x in counts.values()))
    def Y(x,v): return x^U[x][v]
    h=H((x,mult) for x in X)
    a={v:H((Y(x,v),mult) for x in X) for v in V}
    rhs=Q(1)
    for b in V:
        for c in V:
            if c>b^c or c==b:continue
            d=next(x for x in V if x not in (b,c,b^c))
            BC=lambda x:(U[x][b],U[x][c])
            size=Counter(BC(x) for x in X)
            rows=[]
            for x,z in product(X,repeat=2):
                if BC(x)!=BC(z):continue
                B,C=BC(x)
                rows.append((dict(b=B,c=C,x=x,u=Y(x,c),v=Y(x,b^c),w=Y(z,c),r=Y(z,b^c),
                                  a=Y(x,b),s=x^z^B,j=Y(x,d),k=Y(x,d^c)),mult//size[BC(x)]))
            cache={}
            def hcols(k):
                k=frozenset(k)
                if k not in cache:
                    cache[k]=H((tuple(row[i] for i in k),n) for row,n in rows)
                return cache[k]
            def I(u,v,w=''):
                return hcols(u+w)*hcols(v+w)/(hcols(w)*hcols(u+v+w))
            factors=[I('u','r'),I('v','w'),I('ur','vw','s'),I('s','a'),I('buw','x','bu'),
                     I('j','k','b')**2,(hcols('jbc')/hcols('bc'))**2,
                     I('b','a')**2,I('u','v')**3]
            assert min(factors)>=1
            rhs*=prod(factors)
    assert rhs==(prod(a.values())**13/h**35)**3
    assert (rhs==1)==(h==1)

if __name__=='__main__':
    if not __debug__: raise SystemExit("Run with assertions enabled")
    trim()
    ranktest(2,3)
    ranktest(3,2)
    rng=Random(103)
    laws=0
    for M in range(2,9):
        for _ in range(10):
            X=[rng.randrange(8) for _ in range(M)]
            U={}
            for x in sorted(set(X)):
                a,b,c=[rng.randrange(8) for _ in range(3)]
                U[x]=[0,a,b,a^b,c,a^c,b^c,a^b^c]
            copies(X,U)
            laws+=1
    print('Rational loss identities',laws,'copied fibers by direction pair',21*laws)
    print("PASS")

