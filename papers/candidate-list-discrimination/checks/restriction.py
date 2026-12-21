"""Exact tests of the variational restriction step on complex mixed inputs.
No quadrature. Analytic proof in main.tex. SymPy rationals only.
"""
from itertools import combinations
import sympy as S
if not __debug__:raise RuntimeError('Enable assertions')
q=S.Rational
n=6
tags=[0,0,1,2,3,4,5,5]
m=len(tags)
F=S.Matrix(m,4,lambda i,j:((7*i+2*j+i*j)%11-4)+S.I*((i+3*j+i*i*j)%7-3))
X=S.Matrix(m,m,lambda i,j:q((i+1)*(i+4*j+2)%19-8,5)+S.I*q((2*i*i+j)%11-6,3))
G=F*F.H
P=[S.diag(*[int(a==b) for a in tags]) for b in range(n)]
assert sum(P,S.zeros(m))==S.eye(m) and G.rank()==4
def pin(A):return sum([p*A*p for p in P],S.zeros(m))
D=pin(G)
assert D.is_positive_definite and G*D!=D*G and X.H!=X
def form(A,Y):
    r=S.trace(A*Y*Y.H).expand();s=S.trace(A*Y.H*Y).expand()
    assert r.is_rational and s.is_rational
    return r,s
def pair(A,J,Y):return S.trace(((A*J-J*A).H)*Y).expand()
cases=0;missing=0
for k in range(2,n+1):
    t=q(k-2,n-2);p=q(k-1,n-1);p2=p*k/n
    v=X-(1-t)*pin(X)
    Gt=(1-t)*D+t*G
    orig=form(Gt,X);pen=form(D,pin(X))
    tot=[0,0];linear=[0]*n
    lists=list(combinations(range(n),k))
    for subset in lists:
        ix=[i for i,z in enumerate(tags) if z in subset]
        take=lambda x:x.extract(ix,ix)
        A,Y=take(G),take(v)
        costs=form(A,Y)
        for j in range(2): tot[j]+=costs[j]
        for i in range(n):
            v0=pair(A,take(P[i]),Y)
            if i not in subset:
                missing+=1
                assert v0==0 and min(costs)>0
            linear[i]+=v0
        cases+=1
    for j in range(2):
        assert tot[j]/(len(lists)*p2)==orig[j]-(1-t*t/p)*pen[j]
    for i in range(n):
        assert (linear[i]/(len(lists)*p2)-pair(G,P[i],X)).expand()==0
print('PASS exact complex rank-4 Gram on 8 rows, six labels, k=2..6')
print(cases,'distinct lists,',missing,'missing-label trials with nonzero cost.')
print('Both cost orientations and all complex linear pairings agree exactly.')
