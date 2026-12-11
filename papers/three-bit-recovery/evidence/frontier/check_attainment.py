"""Finite exact witnesses and endpoints. Python standard library only."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path

def add(A,B):return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def scale(A,n):return [[n*x for x in a] for a in A]
def mm(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
def sumM(M):
    out=scale(M[0],0)
    for B in M:out=add(out,B)
    return out

def idn(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def tens(A,B):return [[u*v for u in a for v in b] for a in A for b in B]
def outer(u):return [[i*j for j in u] for i in u]
ws=list(product([0,1],repeat=3));even=[w for w in ws if sum(w)%2==0]
P=[]
for w in ws:
    if w in even:P.append(outer([int(w==v) for v in even]));continue
    u=[]
    for v in even:
        diff=[i for i in range(3) if v[i]!=w[i]]
        u.append((-1)**sum(w[:diff[0]]) if len(diff)==1 else 0)
    P.append(scale(outer(u),F(1,3)))
ii=idn(4)
assert all(mm(q,q)==q for q in P)
assert sumM(P)==scale(ii,2)
for i in range(3):
    t=sumM([scale(q,(-1)**w[i]) for q,w in zip(P,ws)])
    assert mm(t,t)==scale(ii,F(8,3))
print('PASS four-dimensional half-success tight frame and three optimal trace norms')
# Real basis change leaves all matrix products and traces invariant. Trine axes T/2.
Z=[[1,0],[0,-1]];Y=[[F(-1,2),F(3,2)],[F(1,2),F(1,2)]]
T=[Z,Y,scale(add(Z,Y),-1)]
TR=[]
for w in ws:
    s=sum(w)
    if s in (0,3):TR.append(scale(idn(2),0));continue
    i=w.index(1) if s==1 else w.index(0)
    TR.append(scale(add(idn(2),scale(T[i],-1 if s==1 else 1)),F(1,2)))
assert sumM(TR)==scale(idn(2),3)
assert all(mm(q,q)==q for q in TR)
for i in range(3):
    a=sumM([scale(q,(-1)**w[i]) for q,w in zip(TR,ws)])
    assert mm(a,a)==scale(idn(2),4)
print('PASS six-word trine, complementary trace norms and both exact caps')
X=[[0,1],[1,0]];Q=[tens(X,idn(2)),tens(Z,X),tens(Z,Z)]
for w in ws:
    A=sumM([scale(q,(-1)**v) for v,q in zip(w,Q)])
    assert mm(A,A)==scale(ii,3)
print('PASS Clifford self-dual frame with bias 1/sqrt(3)')
# In the real quadratic ring, symbolic endpoints show alpha+beta*g=D on both ends.
def lin(k,a,b,g):
    A,B=a;C,H=b;U,V=g
    return A+C*U+k*H*V, B+C*V+H*U
F0=F(0)
for d,D,g in [(3,F(1,4),(0,F(1,3))),(3,F(1,3),(F(2,3),0)),(6,F(1,3),(F(2,3),0)),(6,F(1,2),(0,F(1,3)))]:
    assert lin(d,(0,-F(1,6)),(F(1,2),F(1,4)),g)==(D,0)
for D,g in [(F(1,2),(0,F(1,3))),(F(1),(1,0))]:
    assert lin(6,(-F(1,2),-F(1,2)),(F(3,2),F(1,2)),g)==(D,0)
for D,new in [(F(1),F(1,7)),(F(1,2),F(1,6)),(F(1,3),F(1,5)),(F(1,4),F(1,4))]:
    assert D/(8*D-1)==new and new/(8*new-1)==D
print('PASS all three universal support lines meet endpoints and reciprocal caps give the other four vertices')
