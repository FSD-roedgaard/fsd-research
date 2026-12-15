#!/usr/bin/env python3
"""Internal finite audit of the pointwise QRAC counterexample.
Uses integer arithmetic in Z[i], no packages, no numerical optimizers.
Matrices in this file store numerators, denominators are given explicitly.
Run with python3 qrac_exact.py, without -O.
"""
from itertools import combinations, permutations, product
from fractions import Fraction as F
from math import prod

# Gaussian integers represented as pairs.
o=(0,0)
u=(1,0)
def plus(a,b):
    return a[0]+b[0],a[1]+b[1]
def mul(a,b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]
def scalar(k,a):
    return k*a[0],k*a[1]
def total(seq):
    z=o
    for a in seq:
        z=plus(z,a)
    return z

def matrix(n,f):
    return tuple(tuple(f(i,j) for j in range(n)) for i in range(n))
def diag(values):
    return matrix(len(values),lambda i,j:(values[i],0) if i==j else o)
def identity(n):
    return diag([1]*n)
def blocks(*arrays):
    n=sum(map(len,arrays))
    B=[[o]*n for _ in range(n)]
    start=0
    for A in arrays:
        for i,row in enumerate(A):
            B[start+i][start:start+len(A)]=row
        start+=len(A)
    return tuple(map(tuple,B))
def kron(A,B):
    b=len(B)
    return matrix(len(A)*b,lambda i,j:mul(A[i//b][j//b],B[i%b][j%b]))
def linear(*terms):
    return matrix(len(terms[0][1]),lambda i,j:total(scalar(k,A[i][j]) for k,A in terms))
def mm(A,B):
    n=len(A)
    return matrix(n,lambda i,j:total(mul(A[i][k],B[k][j]) for k in range(n)))
def adj(A):
    return matrix(len(A),lambda i,j:(A[j][i][0],-A[j][i][1]))
def pairing(A,B):
    return total(mul(A[i][j],B[j][i]) for i in range(len(A)) for j in range(len(A)))
def trace(A):
    return total(A[i][i] for i in range(len(A)))
def minor(A,S):
    d=o
    for q in permutations(S):
        inv=sum(a>b for a,b in combinations(q,2))
        a=((-1)**inv,0)
        for i,j in zip(S,q):
            a=mul(a,A[i][j])
        d=plus(d,a)
    return d
def psd_small(A):
    assert A==adj(A)
    for k in range(1,len(A)+1):
        for S in combinations(range(len(A)),k):
            a,b=minor(A,S)
            assert b==0 and a>=0

I=identity(2)
X=((o,u),(u,o))
Y=((o,(0,-1)),((0,1),o))
Z=diag([1,-1])
P=(X,Y,Z)
J=identity(4)
G=(kron(X,I),kron(Y,I),kron(Z,X),kron(Z,Y),kron(Z,Z))
n=5
words=list(product((1,-1), repeat=n))
def qubit(bits):
    # Returns four times the state with queried Bloch entries +/- 1/2.
    return linear((2,I),*zip(bits,P))
def ordinary(bits):
    return kron(qubit(bits[:3]),qubit(bits[3:]))
def bit_sign(bits,i):
    return bits[i]

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    for i,A in enumerate(G):
        assert A==adj(A) and mm(A,A)==J and trace(A)==o
        for j,B in enumerate(G):
            assert linear((1,mm(A,B)),(1,mm(B,A)))==linear((2*int(i==j),J))
    print("Clifford system: 25 exact anticommutator identities")
    special={}
    for j in range(n):
        for s in (1,-1):
            bits=[1]*n
            bits[(j+1)%n]=-1
            bits[j]=s
            assert tuple(bits) not in special
            special[tuple(bits)]=j,s
    assert len(special)==2*n
    flags=[]
    for i in range(n):
        # Query i, classical flag j. Zero bias for i=j.
        f=[0 if j==i else (-1 if i==(j+1)%n else 1) for j in range(n)]
        flags.append(diag(f))
    OB=[kron(X,I),kron(Y,I),kron(Z,I),kron(I,X),kron(I,Y)]
    obs=[blocks(flags[i],G[i],OB[i],diag([0]*3)) for i in range(n)]
    # One common four-qubit (16D) space. Effects (I +/- O_i)/2 are PSD
    # because each O_i is Hermitian and has spectrum in {0,-1,1}.
    for A in obs:
        assert len(A)==16 and adj(A)==A and mm(mm(A,A),A)==A
    states={}
    for x in words:
        if x in special:
            j,s=special[x]
            flag=diag([8*int(k==j) for k in range(n)])
            shared=linear((2,J),(2*s,G[j]))
            psd_small(shared)
            states[x]=blocks(flag,shared,diag([0]*4),diag([0]*3))
        else:
            code=ordinary(x)
            psd_small(code)
            states[x]=blocks(diag([0]*n),diag([0]*4),code,diag([0]*3))
        # These matrices are exactly 16 rho_x.
        R=states[x]
        assert R==adj(R) and trace(R)==(16,0) and len(R)==16
    print("Code: 10 special labels, 22 ordinary labels, 13 occupied dimensions, 16 available")
    print("All states positive and normalized; 5 binary tests positive and complete")
    success=[]
    for x in words:
        for i,A in enumerate(obs):
            a,b=pairing(A,states[x])
            assert b==0
            success.append(F(16+x[i]*a,32))
    assert len(success)==160 and set(success)=={F(3,4)}
    print("All 160 individual success probabilities equal 3/4")
    # Dual witness. For an output y the matrix representing its contribution
    # to average selected correlation is H_y / 40 on the Clifford block.
    # Check the FULL input-space signed combination to rule out hidden
    # contributions from any other block. Check H_y^2 = 5I exactly.
    Hs={}
    for y in words:
        H=linear(*zip(y,G))
        Hs[y]=H
        assert H==adj(H) and mm(H,H)==linear((5,J))
        D=linear(*[(s*y[j],states[x]) for x,(j,s) in special.items()])
        # sum s y_j (16 rho_x) = 4 H_y on the shared block.
        assert D==blocks(diag([0]*5),linear((4,H)),diag([0]*4),diag([0]*3))
    # Thus Re tr sum_y M_y D_y / (10 * 16) <= 4*sqrt(5)/40
    # = 1/(2 sqrt(5)). The asserted error bound 3/8 needs bias >= 1/4.
    p=F(3,4)
    target=1-4*p*(1-p)
    upper_sq=F(1,20)
    assert target==F(1,4) and 0<upper_sq<target**2
    print("32 signed dual matrices checked. Squared bias cap",upper_sq,
          "< required",target**2)
    # The shared block upper bound is tight. The POVM with effects
    # (I + H_y / sqrt(5))/32 has signed marginals Gamma_i / sqrt(5).
    assert linear(*[(1,H) for H in Hs.values()])==diag([0]*4)
    for i in range(n):
        assert linear(*[(y[i],H) for y,H in Hs.items()])==linear((32,G[i]))
    print("Clifford block: matching POVM normalization and all five signed marginals verified")
    # Match the worst-case target on every input. Within a qubit group of
    # h bits the measurement (I + sum y_i sigma_i / sqrt(h)) / 2^h
    # realizes each sign observable sigma_i / sqrt(h). The two groups
    # can be measured on the separate qubits.
    for h in (2,3):
        outputs=list(product((1,-1),repeat=h))
        K={y:linear(*zip(y,P)) for y in outputs}
        assert linear(*[(1,H) for H in K.values()])==diag([0]*2)
        for H in K.values():
            assert H==adj(H) and mm(H,H)==linear((h,I))
        for i in range(h):
            assert linear(*[(y[i],H) for y,H in K.items()])==linear((2**h,P[i]))
    for x in words:
        for i in range(5):
            # The signed bias is a + b/sqrt(h), one summand zero.
            if x in special:
                j,s=special[x]
                a=F(x[i]*flags[i][j][j][0],2)
                b=F(x[i]*s*pairing(G[i],G[j])[0],8)
                h=5
            else:
                a=F(0)
                b=F(x[i]*pairing(OB[i],ordinary(x))[0],16)
                h=3 if i<3 else 2
            assert a>=0 and b>=0 and a*b==0 and a*a+b*b/h>=upper_sq
            if x in special and i==special[x][0]:
                assert a*a+b*b/h==upper_sq
    print("Matching joint bit decoder: all 160 signed bias checks pass, worst squared bias exactly 1/20")
    print("ALL EXACT CHECKS PASSED")
