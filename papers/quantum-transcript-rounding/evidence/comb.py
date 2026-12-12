"""Independent finite checks for nested completion and its sharpness.
Python 3 stdlib, exact integers and fractions throughout.
Weighted flag coordinates replace square roots of positive rationals.
"""
from itertools import product, permutations
from fractions import Fraction as Q
from math import isqrt
from collections import defaultdict

def rows(*args):
    return [[Q(y) for y in x] for x in args]
def eye(d):
    return [[Q(i==j) for j in range(d)] for i in range(d)]
def tr(A):
    return sum(A[i][i] for i in range(len(A)))
def t(A):
    return [list(r) for r in zip(*A)]
def mul(*args):
    A=args[0]
    for B in args[1:]:
        assert len(A[0])==len(B)
        C=t(B)
        A=[[sum(a*b for a,b in zip(row,col) if a and b) for col in C] for row in A]
    return A
def scale(z,A):
    return [[z*a for a in row] for row in A]
def add(A,B,s=1):
    return [[a+s*b for a,b in zip(row,col)] for row,col in zip(A,B)]
def sub(A,B):
    return add(A,B,-1)
def inv2(A):
    (a,b),(c,d)=A
    return scale(Q(1,a*d-b*c),rows([d,-b],[-c,a]))
def outer(v,w):
    return [[x*y for y in w] for x in v]
def diag(entries):
    return [list(e if i==j else Q(0) for j in range(len(entries))) for i,e in enumerate(entries)]
def decomp(A):
    """PSD decomposition into weighted vector projectors via exact elimination."""
    assert A==t(A)
    for i in range(len(A)):
        if A[i][i]:
            assert A[i][i]>0
            v=[x/A[i][i] for x in A[i]]
            yield A[i][i], v
            A=sub(A,scale(A[i][i],outer(v,v)))
    assert not any(any(r) for r in A)
def check(A):
    return len(list(decomp(A)))

# A binary output, qubit input. Two output blocks R0,R1 below.
# S=ER has both blocks equal to Y. The positive shift is diagonal;
# Y does not commute with either original block. 2x2 square roots are
# chosen rationally. A common scale 1/4 is applied after both checks.
v=Q(2,3)
Y=rows([1,v],[v,1])
r=Q(16,31)
u=(2*r+r*r)*(1-v*v)
assert u==Q(2080,2883)
rad=(1+r)*(1-v*v)
h=Q(214,93)
sigma=Q(0); total=Q(0); original=Q(0)
old=[]
for j in range(2):
    signs=[u,-u][::1-2*j]
    R=add(Y,diag(signs))
    A=add(Y,diag([max(z,0) for z in signs]))
    check(R);check(Y);check(sub(A,R));check(sub(A,Y))
    assert mul(R,Y)!=mul(Y,R)
    assert h*h==tr(mul(A,Y))+2*rad
    K=scale(1/h,add(Y,scale(rad,inv2(A))))
    check(K);check(sub(eye(2),K)); check(sub(Y,scale(Q(1,4),R)))
    assert mul(K,A,K)==Y
    B=sub(K,mul(K,K))
    H=sub(Y,mul(K,R,K))
    check(B);check(H)
    assert tr(H)>0
    # Stack auxiliary Kraus operators with the norm of the flag carrying
    # each coefficient. For this check we use the local slack trace.
    # Here R and Y have equal trace on each block, so this direct sum
    # of local reset maps is also valid on the two-block input.
    blocks=[(Q(1),K)]
    for a,x in decomp(H):
        for b,y in decomp(B):
            blocks.append((a*b/tr(H),outer(x,y)))
    W=diag([w for w,_ in blocks for _ in range(2)])
    V=sum([M for _,M in blocks],[])
    D=mul(t(V),W)
    assert mul(D,V)==K
    P=mul(V,inv2(K),D)
    assert mul(P,P)==P and mul(t(P),W)==mul(W,P)
    assert [p[:2] for p in P]==V
    T=scale(0,R)
    for w,M in blocks:
        T=add(T,scale(w,mul(M,R,t(M))))
    check(sub(Y,T))
    assert tr(T)==tr(mul(K,R)) and tr(T)<=tr(R)
    # The compressed projection and discarded-flag substate act
    # differently. Both are checked directly, including the loss.
    assert mul(K,R)!=mul(R,K)
    old.append((R,T,K))
    total+=tr(T)/4
    original+=tr(R)/4
    sigma+=sum(abs(z) for z in signs)/8
assert add(old[0][0],old[1][0])==scale(2,Y)
assert original==1 and 0<1-total<=Q(2,3)*sigma
print("Exact noncommuting blocks, rational projective lift, reset slack: PASS")
print("sum trace defect",sigma,"projection loss",1-total)

# Second-stage product extension checks, allowing conditional rotations
# of the second marginal by the first classical output. These rotations
# are swaps of which block belongs to the second output digit.
# Store matrix products in the tensor factors and work block by block.
def kron(A,B):
    return [[x*y for x in row for y in col] for row in A for col in B]
R2={};W2={};C2={}
for i,j in product(range(2),repeat=2):
    r1,t1,k1=old[i];r2,t2,k2=old[i^j]
    R2[i,j]=scale(Q(1,16),kron(r1,r2))
    W2[i,j]=scale(Q(1,16),kron(t1,t2))
    C2[i,j]=scale(Q(1,16),kron(Y,Y))
    # Positive domination and telescoping of both losses.
    check(sub(C2[i,j],W2[i,j]))
    assert tr(W2[i,j])==tr(mul(kron(k1,k2),R2[i,j]))
    assert mul(kron(k1,eye(2)),R2[i,j])!=mul(R2[i,j],kron(k1,eye(2)))
assert sum(map(tr,R2.values()))==sum(map(tr,C2.values()))==1
assert sum(map(tr,W2.values()))==total**2
assert 1-total**2<=Q(2,3)*2*sigma
print("Two overlapping prefixes, total projection loss",1-total**2)
# A naive Naimark lift puts the rejected component back on a forbidden
# eigenspace. In a commuting problem R=diag(4,1)/5 and S=diag(1,4)/5,
# K=diag(1/2,1) and the usual sqrt(K-K^2) complement doubles S[0,0].
assert Q(4,5)*(Q(1,4)+Q(1,4))>Q(1,5)
print("Naive Naimark complement fails the required marginal inequality: PASS")

# Normalized pure Choi amplitude enumeration: one term per output
# word, each with the same amplitude 1/sqrt(d^n). Future labels keep
# all unused output ports and the control. Every labelled Bell test
# is evaluated by tracing the untouched registers.
m=2;d=3;n=2*m+1; N=d**n
C=0;U=[1,2];V=[3,4]
def tensor(J=None,order=None):
    for a in product(range(d),repeat=n):
        x=[0]*n
        if order is None:
            f=list(a)
            for i in range(m):
                if i in J:
                    x[V[i]]=a[U[i]]
                    f[U[i]]=0
                elif a[C]==i+1:
                    x[U[i]]=a[V[i]]
                    f[V[i]]=0
        else:
            for aa,bb in zip(order,order[1:]):
                x[bb]=a[aa]
            f=[a[order[-1]]]
        yield a,tuple(x),tuple(f)
def bell(z,A,B,ctl=None):
    vals=defaultdict(int)
    for a,x,f in z:
        if ctl is not None and a[C]!=ctl:continue
        if a[A]!=x[B]:continue
        vals[a[:A]+a[A+1:],x[:B]+x[B+1:],f]+=1
    return Q(sum(v*v for v in vals.values()),d*N)
for J in [(0,),(1,),()]:
    Z=list(tensor(J))
    assert len(set((x,f) for _,x,f in Z))==N
    for i in range(m):
        assert bell(Z,V[i],U[i],i+1)==Q(1,d)*(1 if i not in J else Q(1,d*d))
        assert bell(Z,U[i],V[i])==(1 if i in J else Q(1,d*d))
    assert sum(a[C]>m or a[C]==0 for a,x,f in Z)==N*(1-Q(m,d))
for pi in permutations(range(n)):
    Z=list(tensor(order=pi))
    for i in range(m):
        if pi.index(U[i])<pi.index(V[i]):
            assert bell(Z,V[i],U[i],i+1)==Q(1,d**3)
        else:
            assert bell(Z,U[i],V[i])==Q(1,d**2)
print("Trigger and Bell probabilities from pure tensors on 120 ordered paths: PASS")

# Exact numeric enclosures for the all-lists lower family. m=k^4,
# l=k^2. Split competitors at k^3 reversed pairs. In the first case
# the chance to miss all flagged contacts is <= 1/(1+k). In the
# second case use a rational unit test vector near the top eigenvector
# and round every radical in the unfavorable direction.
unit=10**12
def lo(x):
    assert x>=0
    return Q(isqrt(x.numerator*unit**2//x.denominator),unit)
def hi(x): return lo(x)+Q(1,unit)
for x in [Q(1,4),Q(1,2),Q(3,4),Q(1)]:
    k=2**16;m=k**4;l=k**2
    d=m*x.denominator//x.numerator+1
    upper=(x+hi(4*x-3*x*x))/2
    lower1=1-Q(1,1+k)-Q(m,d*d)
    pmin=Q(m-k**3,d);pmax=Q(m,d)
    assert 0<pmin<=pmax<1 and pmin>Q(l,d)
    if x==1:
        a,b=Q(0),Q(1)
    else:
        # eigenvector proportional to (sqrt(x(1-x)),g(x)).
        ratio=lo(x*(1-x))/upper
        z=ratio/(1+hi(1+ratio**2))
        a,b=2*z/(1+z*z),(1-z*z)/(1+z*z)
    assert a*a+b*b==1
    lower2=(a*lo(1-pmax)+b*lo(pmin-Q(l,d)))**2-(a*hi(1-pmin)+b*hi(pmax/d**2))**2
    lower=min(lower1,lower2)
    assert 0<lower<=upper and upper-lower<Q(1,1000)
    print("x",x,"lower rounded down",int(lower*10**6),"/ 10^6, g upper rounded up",int(upper*10**6)+1,"/ 10^6")
print("PASS. Finite inequality checks only, no laboratory simulation at large m.")
