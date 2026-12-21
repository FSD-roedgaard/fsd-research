"""Exact finite nondivisible lower certificate for d=4, j=3, k=4.

The reference is the complex conjugate of V_(2,1), realized as
the first-two symmetric three-tensor space orthogonal to Sym^3.
Its 20 basis columns below are integral. M_l is the sum of
three unnormalized Bell projectors on the reference slots and
leaf l. The occupied Choi support projection on one leaf is
X_l = (8 M_l - M_l^2)/15 (eigenvalues 0,3,5 for M_l).
We test 52 I - 15 sum_l X_l on four-leaf weight blocks.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import factorial


def columns():
    for a,b in permutations(range(4),2):
        yield {(a,a,b):2, (a,b,a):-1, (b,a,a):-1}
    for a,b,c in combinations(range(4),3):
        for p,q,r in ((a,c,b),(b,c,a)):
            yield {(a,b,c):1,(b,a,c):1,(p,q,r):-1,(q,p,r):-1}


def M(v, l):
    z = Counter()
    for w,val in v.items():
        for i in range(3):
            if w[i] == w[l]:
                for a in range(4):
                    q=list(w)
                    q[i]=q[l]=a
                    z[tuple(q)]+=val
    return {w:t for w,t in z.items() if t}


def hamiltonian(v):
    z = Counter({w:52*t for w,t in v.items()})
    for l in range(3,7):
        u = M(v,l)
        z.subtract({w:8*t for w,t in u.items()})
        z.update(M(u,l))
    return {w:t for w,t in z.items() if t}


def dot(u,v):
    return sum(t*v.get(w,0) for w,t in u.items())


def psd(A):
    # Fraction-free positive symmetric elimination.
    # Store just the upper triangle after checking symmetry.
    n = len(A)
    assert all(A[i][j]==A[j][i] for i in range(n) for j in range(i))
    den = 1
    nullity = 0
    for i in range(n):
        R=A[i]
        x=R[i]
        assert x>=0
        if not x:
            assert all(a==0 for a in R[i:])
            nullity+=1
            continue
        for j in range(i+1,n):
            Y=A[j]
            y=R[j]
            for l in range(j,n):
                q,r=divmod(x*Y[l]-y*R[l],den)
                assert not r
                Y[l]=q
        den=x
    return nullity


def sector(k):
    out=defaultdict(list)
    for v in columns():
        u=next(iter(v))
        # Basis columns lie in the symmetric pair minus the full symmetry.
        assert sum(v.values())==0
        for w,x in v.items():
            assert v[w[1],w[0],w[2]]==x and sorted(w)==sorted(u)
        for y in product(range(4),repeat=k):
            weight=tuple(y.count(i)-u.count(i) for i in range(4))
            if weight==tuple(sorted(weight,reverse=True)):
                out[weight].append({w+y:t for w,t in v.items()})
    return out


def mult(w):
    a=factorial(4)
    for x in Counter(w).values():a//=factorial(x)
    return a


assert len(list(columns()))==20
rank=0
for w,vs in sector(1).items():
    assert psd([[dot(u,v) for v in vs]for u in vs])==0
    rank+=mult(w)*len(vs)
    for v in vs:
        a=M(v,3); b=M(a,3); c=M(b,3)
        assert all(c.get(x,0)-8*b.get(x,0)+15*a.get(x,0)==0
                   for x in set(a)|set(b)|set(c))
assert rank==80
total=nullity=0
for w,vs in sorted(sector(4).items()):
    hv=[hamiltonian(v) for v in vs]
    for v in hv:
        for x in v:
            assert tuple(x[3:].count(i)-x[:3].count(i) for i in range(4))==w
    n=psd([[dot(u,v) for v in hv]for u in vs])
    total+=mult(w)*len(vs)
    nullity+=mult(w)*n
    print(w,'size',len(vs),'nullity',n)
assert total==5120 and nullity==12
print('PASS dimension',total,'nullity',nullity)
print('Optimal occupied test mean 52/60 = 13/15. Exact level gap 2/15.')

def interpolation():
    # Exact int64 arithmetic. Work in the ambient 4^3 x 4 tensor
    # space. R is 6 times the reference projector. F is the
    # untransposed cross sum. P is 48 times the upper Pieri projector.
    import numpy as np
    I=np.eye(256,dtype=np.int64)
    coords=np.arange(256).reshape((4,)*4)
    def perm(idx):return I[coords.transpose(idx).ravel()]
    R=3*(I+perm((1,0,2,3)))-sum(perm(p+(3,)) for p in permutations(range(3)))
    def swap(i):
        p=list(range(4));p[i],p[3]=p[3],p[i]
        return perm(p)
    F=sum(swap(i) for i in range(3))
    assert np.array_equal(R@R,6*R) and np.trace(R)==6*80
    assert np.array_equal(F@R,R@F)
    P=F@(F+2*I)@R
    assert np.array_equal(P@P,48*P) and np.trace(P)==48*45
    def blocktr(B):return B.reshape(64,4,64,4).trace(axis1=1,axis2=3)
    def pt(B):return B.reshape(64,4,64,4).transpose(2,1,0,3).reshape(256,256)
    R0=R[::4,::4]
    assert np.array_equal(blocktr(P),18*R0)
    # P/48 is the full Cartan product projector. P/(48*45) is
    # also the common unitary twirl of the product of a highest
    # reference vector and the highest leaf vector. Its reference
    # partial transpose is the normalized Choi of an EB channel.
    A=pt(F)@R # 6 times M.
    assert np.array_equal(A,pt(F@R))
    assert np.array_equal(A@(A-18*I)@(A-30*I),0*I)
    # Orthogonal spectral projectors at 5 and 3, multiplied by 360.
    H5=A@(A-18*I)
    H3=5*A@(30*I-A)
    assert np.all(H3%3==0)
    H3=H3//3
    assert np.array_equal(H5@H5,360*H5)
    assert np.array_equal(H3@H3,360*H3)
    assert np.array_equal(H5@H3,0*I)
    H0=60*R-H5-H3
    from fractions import Fraction as Q
    def scores(Z,norm):
        return tuple(Q(int(np.trace(H@Z)),360*norm) for H in (H5,H3,H0))
    w=scores(A,6*3*20)
    p=scores(pt(P),48*45)
    assert w==(Q(1,2),Q(1,2),0)
    assert p==(Q(3,10),Q(1,6),Q(8,15))
    # Heisenberg test on every matrix unit, including off-diagonal.
    # Multiplying the adjoint formula by 48^2*45 clears denominators.
    # Absolute entries of P at most 48 by idempotence, so 256^2*48^2
    # times all remaining factors here is well inside int64.
    one=np.eye(4,dtype=np.int64)
    for i,j in product(range(4),repeat=2):
        Y=np.zeros((4,4),np.int64);Y[i,j]=1
        T=sum(np.kron(np.eye(4**a,dtype=np.int64),
                       np.kron(Y,np.eye(4**(2-a),dtype=np.int64))) for a in range(3))
        J=np.kron(np.eye(64,dtype=np.int64),Y)
        H=np.kron(T,one)+J
        assert np.array_equal(P@H,H@P)
        lhs=20*blocktr(P@H@P)
        rhs=(48**2*45//6)*(T@R0)+20*48*blocktr(P@J)
        assert np.array_equal(lhs,rhs)
    print('PASS ν=(2,1), independent 256-dimensional interpolation, 16 matrix units')
    print('Sector normalized weights at 5,3,0:',*w)
    print('Separable normalized weights:',*p)
    print('Four-site interpolated weights:',*((3*x+y)/4 for x,y in zip(w,p)))


interpolation()
