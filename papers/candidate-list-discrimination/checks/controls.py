"""Additional mathematical controls. Python 3 standard library. No external data.
The fourth test uses an integer matrix polynomial with a geometric norm bound.
Interval containment of zero is evidence for consistency, not proof of an identity.
"""
from math import comb
from itertools import combinations
from fractions import Fraction as Q
if not __debug__:
    raise RuntimeError('Requires assertions')

# Test a+b*sqrt(c)>0 over the rationals, without a floating square root.
def positive(a,b,c):
    assert c>=0
    if c==0 or not b:return a>0
    if b>0:return a>=0 or b*b*c>a*a
    return a>0 and a*a>b*b*c
count=0
for n in range(3,161):
    for k in range(3,n+1):
        c2=Q(n-k+1,n); u2=Q(n-k,n-2)
        # P(c)=A+2c-2u(1+c). Square after moving the last term.
        A=n*c2/(n-1)+u2
        assert positive(A*A+4*c2-4*u2*(1+c2),4*A-8*u2,c2)
        count+=1
print('PASS scalar adjacent margins via rational sign comparisons',count)

# Rank-one Gram matrices with masses m, including lists of all zero mass.
def rank_error(m):
    tot=sum(m)
    return tot-Q(sum(x*x for x in m),tot) if tot else Q(0)
for masses in [[7,0,0,0,0,0],[1]*6,[2,0,7,0,11,3]]:
    full=rank_error(masses)
    for k in range(2,7):
        num=sum(map(rank_error,combinations(masses,k)))
        B=num/comb(4,k-2)
        assert bool(B)==bool(full)
        if masses==[1]*6:assert full/B==Q(k,6)
        if masses[0]==2 and k==6:assert full==B
print('PASS singular rank-one cases including vanishing denominators, 15 list problems')

# A 7-dimensional Gram matrix on 6 labels. One repeated label is a genuine block.
lab=[0,0,1,2,3,4,5]
n=len(lab)
def make(m,f):
    return [[f(i,j) for j in range(m)] for i in range(m)]
def cut(a,I):
    return [[a[i][j] for j in I] for i in I]
def map2(a,b,f):
    return [[f(u,v) for u,v in zip(x,y)] for x,y in zip(a,b)]
def scale(a,c):
    return [[x*c for x in r] for r in a]
def plus(a,b):return map2(a,b,lambda x,y:x+y)
def minus(a,b):return map2(a,b,lambda x,y:x-y)
def mat(a,b):
    bt=list(zip(*b))
    return [[sum(x*y for x,y in zip(r,c)) for c in bt] for r in a]
def pin(a):
    return make(n,lambda i,j:a[i][j] if lab[i]==lab[j] else 0)
def off(a):return minus(a,pin(a))
h=[3,4,4,3,3,4,3]
G=make(n,lambda i,j: h[i]**2 if i==j else 0 if lab[i]==lab[j] else
       (1 if ((i+1)*(j+1)+i*i+j*j)%5 in (0,1,3) else -1))
D=pin(G)
def lists(k):
    for S in combinations(range(6),k):
        yield [i for i in range(n) if lab[i] in S]
def trace_cost(g,x):
    # frobenius product of X with GX
    return sum(u*v for a,b in zip(x,mat(g,x)) for u,v in zip(a,b))
def linear(g,x,labels,i):
    return sum(g[a][b]*x[a][b]*((labels[b]==i)-(labels[a]==i))
               for a in range(len(x)) for b in range(len(x)))
total=0;absent=0
for j in [0,1,2]:
    X=make(n,lambda a,b: ((7*a+5*b+7*a*b+j)%13)-5)
    for X0 in [X,list(zip(*X))]:
        for k in range(2,7):
            t=Q(k-2,4); p=Q(k-1,5); m=comb(4,k-2)
            gt=plus(D,scale(off(G),t))
            trial=plus(off(X0),scale(pin(X0),t))
            left=sum(trace_cost(cut(G,I),cut(trial,I)) for I in lists(k))/m
            right=trace_cost(gt,X0)-(1-t*t/p)*trace_cost(D,pin(X0))
            assert left==right
            if k<6:assert left!=trace_cost(gt,X0)
            for i in range(6):
                ss=0
                for I in lists(k):
                    ll=[lab[a] for a in I]; tr=cut(trial,I)
                    if i not in ll:
                        assert linear(cut(G,I),tr,ll,i)==0
                        if trace_cost(cut(G,I),tr)>0:absent+=1
                    ss+=linear(cut(G,I),tr,ll,i)
                assert ss/m==linear(G,X0,lab,i)
            total+=1
print('PASS two orientations of the sampled cost',total,'trials with',absent,'absent-label positive costs')

# Rigorous outward interval arithmetic on fixed-point integers.
S=10**24
class Ival:
    def __init__(self,lo,hi):
        assert type(lo)==type(hi)==int and lo<=hi
        self.lo=lo;self.hi=hi
    def __add__(self,b):
        b=enc(b)
        return Ival(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __neg__(self):return Ival(-self.hi,-self.lo)
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return (-self)+b
    def __mul__(self,b):
        b=enc(b)
        v=[x*y for x in (self.lo,self.hi) for y in (b.lo,b.hi)]
        return Ival(min(v)//S,-((-max(v))//S))
    __rmul__=__mul__
def enc(x):
    if isinstance(x,Ival):return x
    q=Q(x)*S
    return Ival(q.numerator//q.denominator,-((-q.numerator)//q.denominator))
def small(x):
    assert x.lo<=0<=x.hi and x.hi-x.lo<10**8,(x.lo,x.hi)
def pos(x):assert x.lo>0,(x.lo,x.hi)
def show(x):
    return '[%d,%d] / 10^24'%(x.lo,x.hi)
def root(aa):
    # aa=4A. By the row sums, the spectrum of A is in [3,25].
    m=len(aa); Id=make(m,lambda i,j:int(i==j))
    assert aa==[list(r) for r in zip(*aa)]
    for i,r in enumerate(aa):
        rem=sum(map(abs,r))-abs(r[i])
        assert 12<=r[i]-rem<=r[i]+rem<=100
    # sqrt(A) = 5(I-2 sum_{j>=1} Cat_(j-1) (100I-aa)^j/400^j).
    # The tail norm is at most 5*(22/25)^(degree+1) by positivity
    # of all scalar terms subtracted and their total weight 1 at x=1.
    degree=500; assert 5*22**(degree+1)*S < 25**(degree+1)
    C=minus(scale(Id,100),aa)
    power=Id; pol=Id; den=1
    for k in range(1,degree+1):
        power=mat(power,C)
        pol=minus(scale(pol,400),scale(power,2*(comb(2*k-2,k-1)//k)))
        den*=400
    return [[Ival((5*S*x)//den-1,-((-5*S*x)//den)+1) for x in row] for row in pol]
def tr(a):return sum(a[i][i] for i in range(len(a)))
def ip(a,b):return tr(mat(a,b))
def sq(a):return mat(a,a)
def energy(a):return ip(a,a)
def err(rootmat,labels):
    return sum(x*x for i,r in enumerate(rootmat) for j,x in enumerate(r) if labels[i]!=labels[j])
F=root(scale(G,4)); R=root(plus(D,scale(G,3)))
H=make(n,lambda i,j:h[i] if i==j else 0)
Id=make(n,lambda i,j:int(i==j))
Z=scale(minus(R,H),Q(4,3))
Y=minus(plus(H,Z),F)
L=scale(pin(Z),-1); M=pin(Y); W=plus(Y,scale(Z,Q(1,2)))
T=make(n,lambda i,j:L[i][j]*Q(2,h[i]+h[j]))
for U in (T,minus(scale(Id,Q(2,3)),T)):
    for i in range(n):pos(U[i][i])
    pos(U[0][0]*U[1][1]-U[0][1]*U[1][0])
for A,B in [(H,L),(M,L),(H,M)]:
    c=minus(mat(A,B),mat(B,A))[0][1]
    assert c.lo>0 or c.hi<0
e=energy(off(F)); a=energy(off(Z)); r=energy(off(Y))
ell=energy(L); d=energy(M); b=ip(L,M); w=energy(off(W))
small(ip(T,sq(Z))*Q(3,4)-ell*2)
small(ip(T,sq(minus(Z,Y)))-ell*2-b*2)
small(d+w-ip(T,sq(Y))*Q(3,2)-ip(minus(Id,T),sq(W))-ell*Q(3,4))
small(r+d+ip(F,Y)*2-(a+ell)*Q(1,4))
pos(a*Q(5,4)-e*Q(1,2)-r*Q(7,10))
pos(a*Q(3,2)-e*Q(1,2)-r*Q(3,2)-2*d)
B=sum(err(root(scale(cut(G,I),4)),[lab[j] for j in I]) for I in lists(5))*Q(1,4)
pos(B-a);pos(a)
bad=make(n,lambda i,j:L[i][j]*Q(1,h[i]))
res=ip(bad,sq(Z))*Q(3,4)-2*ell
pos(res)
print('PASS outward interval enclosures at N=6, k=5. Noncommuting H,L,M, T range, compression and both transfers.')
print('B(5) minus a',show(B-a))
print('False left-division replacement fails with residual',show(res))
print('Finite controls only. The operator inequalities and all-size hierarchy require the written proof.')
