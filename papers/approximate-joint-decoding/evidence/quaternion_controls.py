"""Exact Gaussian-rational checks for a quaternionic connection on the three-cube."""
from sympy import I, Matrix, Rational, eye, zeros, diag
U=Matrix([[I,0],[0,-I]])
V=Matrix([[0,1],[-1,0]])
W=U*V
g=[U,(3*U+4*V)/5,(3*U+4*W)/5]
weights=[Rational(1,4),Rational(1,3),Rational(5,12)]
A=zeros(16)
T=diag(*([V]*8))
for i,u in enumerate(g):
    assert u*u.H==eye(2) and u*u==-eye(2)
    for x in range(8):
        y=x^(1<<i)
        if x<y:
            A[2*x:2*x+2,2*y:2*y+2]=weights[i]*u
            A[2*y:2*y+2,2*x:2*x+2]=weights[i]*u.H
assert A==A.H and T*A.conjugate()==A*T
for i in range(3):
    B=zeros(16)
    for x in range(8):
        y=x^(1<<i)
        B[2*x:2*x+2,2*y:2*y+2]=(-1)**((x>>i)&1)*eye(2)
    assert B*A*B.H==A
cycles=[g[0]*g[i]*g[0].H*g[i].H for i in (1,2)]
C=cycles[0]*cycles[1]-cycles[1]*cycles[0]
assert C!=zeros(2)
print('PASS exact weighted Hermiticity, antiunitary symmetry, all three translation gauges.')
print('Squared Hilbert–Schmidt norm of noncommuting cycle commutator:',(C.H*C).trace())
