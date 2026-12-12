"""Exact trace-polynomial checks for the dimension-free gap proof.

Python 3.9+, standard library only. Run as python3 check_trace.py.
Words are reduced using explicit elementary identities. A match proves
the corresponding formal trace equality. No positivity, asymptotics or
physical realization is inferred from the matches. The negative control
uses separate concrete integer matrices.
"""
from fractions import Fraction as Q
from collections import defaultdict
from functools import lru_cache

def adj(w):
    # All letters except U and u are Hermitian. Here u denotes U*.
    return w[::-1].translate(str.maketrans('Uu','uU'))

@lru_cache(None)
def normal(w):
    # Justified relations: U is unitary and L, Z, H mutually commute.
    while True:
        v = w.replace('Uu','').replace('uU','')
        v = v.replace('ZL','LZ').replace('ZH','HZ').replace('LH','HL')
        if v == w:
            return w
        w = v

@lru_cache(None)
def trnormal(w):
    # Rotate the trace, commute adjacent H,L,Z or remove U times its inverse.
    queue = [w]
    seen = set()
    while queue:
        word = queue.pop()
        if word not in seen:
            seen.add(word)
            queue.append(word[1:]+word[:1])
            if word[:2] in ('Uu','uU'):
                queue.append(word[2:])
            if len(word)>=2 and word[0] in 'HLZ' and word[1] in 'HLZ':
                queue.append(word[1]+word[0]+word[2:])
    return min(seen, key=lambda v:(len(v),v))

class P:
    def __init__(self, terms):
        self.data=defaultdict(Q)
        for word, coef in terms:
            self.data[normal(word)] += coef
        self.data={k:v for k,v in self.data.items() if v}
    def __add__(self, other):
        return P(list(self.data.items())+list(poly(other).data.items()))
    __radd__=__add__
    def __neg__(self):
        return P((k,-v) for k,v in self.data.items())
    def __sub__(self,other):
        return self+-poly(other)
    def __rsub__(self,other):
        return -self+other
    def __mul__(self,other):
        return P((w+v,a*b) for w,a in self.data.items()
                 for v,b in poly(other).data.items())
    __rmul__=__mul__
    def __truediv__(self,n):
        return self*Q(1,n)
    @property
    def star(self):
        return P((adj(w),a) for w,a in self.data.items())
    @property
    def real(self):
        # Only use .real inside a trace.
        return (self+self.star)/2

def poly(p):
    if isinstance(p,P):
        return p
    if isinstance(p,str):
        return P([(p,Q(1))])
    return P([('',Q(p))])

def hs2(p):
    # Squared Hilbert--Schmidt norm inside a trace.
    return p.star*p

def verify(label,p,q,trace=True):
    d=poly(p)-poly(q)
    if trace:
        d=P((trnormal(w),a) for w,a in d.data.items())
    if d.data:
        raise ArithmeticError((label,d.data))
    print('PASS',label)

X,Y,U,H,M,L,Z,T,W,A = map(poly,'XYUHMLZTWA')
u=U.star
F=X*U-U*Y
J=1-U
C=X-Y
g2=2*(X*X+Y*Y-2*(X*U*Y).real)-hs2(C)
G2=X*J*Y*J.star
verify('edge split',C,X*J+F-J*Y,False)
verify('edge gap',g2,hs2(F)+2*G2)
verify('sum of two endpoint energies',hs2(X*J)+hs2(J*Y),hs2(C-F)+2*G2)
verify('transport reversal',Y*u,u*X-u*F*u,False)
verify('multiply transport by defect',X*J.star*X,-X*J*Y*u-X*J*u*F*u,False)
verify('first weighted energy',hs2(H*X*J),2*(H*H*X*J.star*X).real)
verify('opposite weighted energy',hs2(J*Y*H),2*(H*H*Y*J*Y).real)
verify('endpoint commutator',C*H-H*C,(C-H*M)*H-H*(C-M*H),False)
verify('fourth moment with commutator',hs2(C*H),
       (H*C*H*C).real+hs2(C*H-H*C)/2)
verify('oriented fourth moment',H*C*H*C,
       (H*X*J)*(H*C)-(J*Y*H)*(C*H)+H*C*H*F)
verify('clipped fourth moment with commutator',hs2(C*L),
       (L*C*L*C).real+hs2(C*L-L*C)/2)
verify('clipped oriented fourth moment',L*C*L*C,
       (L*X*J)*(L*C)-(J*Y*L)*(C*L)+L*C*L*F)
verify('clipped substitution residual, Z=HL',
       L*C-H*L*M,L*(C-H*M),False)
verify('clipped substitution residual, reversed',
       C*L-M*H*L,(C-M*H)*L,False)
verify('half-subtraction cancellation',
       L*X*J*M*Z-J*Y*L*Z*M,
       L*X*J*(M-Y/2)*Z-J*Y*L*Z*(M-X/2))
# Mean of the last term on the right vanishes when X averages to M.
verify('centering the second moment',
       hs2(Z*(M-X/2)),hs2(Z*X)/4+(Z*Z*M*(M-X)).real)
verify('last pairing',
       M*L*X*J-L*M*J*Y,L*X*J*(M-Y)+L*(X-M)*J*Y)
# T=T_s, W=T_t. No algebraic relation with X or Y here.
RX=M-X-X*T/2
RY=M-Y-Y*W/2
verify('two residual adjustments',
       L*X*J*(M-Y)+L*(X-M)*J*Y,
       L*X*J*RY-L*RX.star*J*Y + (L*X*J*Y*W-L*T*X*J*Y)/2)
verify('vertex residual',
       RX-M*(T+T*T)/2, -(X-M*(1-T))*(1+T/2),False)
verify('opposite average',
       (hs2(M*(T+T*T)/2)+hs2(M*(-T+T*T)/2))/2,
       (hs2(M*T)+hs2(M*T*T))/4)

# Negative control on real 2-by-2 matrices. A tempting norm expansion
# places H on the wrong side. Take Y=diag(1,0), H=diag(0,1),
# U the swap, X=0. The maximizing condition on U is then automatic.
def times(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)]
            for i in range(2)]
def norm2(a):
    return sum(x*x for row in a for x in row)
y=[[1,0],[0,0]]
h=[[0,0],[0,1]]
j=[[1,-1],[-1,1]]
l=norm2(times(h,times(j,y)))
r=norm2(times(times(j,y),h))
if (l,r)!=(1,0):
    raise ArithmeticError('negative control failed')
print('PASS negative control: ||HJY||^2 = 1 differs from ||JYH||^2 = 0')
