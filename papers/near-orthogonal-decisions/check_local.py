"""Verify all-partition and tangent identities plus independent near-orthogonal controls."""
from fractions import Fraction as F
import itertools
import numpy as np
from scipy.linalg import expm
import sympy as sy
from z3 import Reals, SolverFor, unsat

x,y,p,q,k,b = sy.symbols('x y p q k b', positive=True)
quad=q*(b+k*y)**2+p*(b-k*x)**2
opt=sy.solve(sy.diff(quad,k),k)[0]
assert sy.factor(quad.subs(k,opt)-b*b*(x+y)**2*p*q/(p*x*x+q*y*y))==0
print('PASS symbolic minimum for arbitrary strictly positive asymmetric losses and eigenvalues')

# Exact ternary derivative can be verified against Helstrom when only two modes
# cross. The discriminating loss is the unit-cost error for two reweighted states.
lam,mu,c,h=sy.symbols('lambda mu c h',positive=True)
eps=sy.symbols('t',real=True)
s=p*lam+q*mu
expr=(s-sy.sqrt(s*s-4*p*q*eps*eps*h*h))/2
assert sy.simplify(sy.diff(expr,eps,2).subs(eps,0)/2-p*q*h*h/s)==0
print('PASS exact binary Helstrom expansion including asymmetric priors and costs')
# Root-risk compression rearrangement: necessary when e>tau.
a,v,t=Reals('a v t')
sol=SolverFor('QF_NRA')
sol.add(a>=0,v>=0,t>=0,(a+v)**2>=t*t,a<t-v)
assert sol.check()==unsat
print('PASS Z3 nonnegative square-root rearrangement')

rng=np.random.default_rng(481517)
def sqrt_psd(x):
    eig,U=np.linalg.eigh(x); assert min(eig)>-2.e-12
    return (U*np.sqrt(np.maximum(eig,0)))@U.conj().T
def cuts(labels):
    seen=set()
    for z in itertools.product(range(len(labels)),repeat=len(labels)):
        renamed=tuple(dict.fromkeys(z))
        if renamed!=tuple(range(len(renamed))):continue
        if z not in seen:seen.add(z);yield z
def loss_energy(G,lam,partition):
    return sum(abs(G[a,b])**2/(lam[a]+lam[b]) for b in range(len(lam))
               for a in range(b) if partition[a]!=partition[b])
def signed_error(G,sgn):
    v=sqrt_psd(G);signed=(v*np.array(sgn))@v
    return (np.trace(G).real-np.abs(np.linalg.eigvalsh(signed)).sum())/2
count=0
for rep in range(12):
    n=5;labels=(0,0,1,2,3)
    lam=rng.uniform(.01,1,n);lam/=lam.sum()
    H=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n));H=(H+H.conj().T)/2
    H*=np.not_equal.outer(labels,labels)
    A=np.diag(np.sqrt(lam))
    H/=np.linalg.norm(H,2)
    delta=.03+.07*rep
    G=A@(np.eye(n)+delta*H)@A
    for cat in cuts(range(4)):
        part=tuple(cat[i] for i in labels);categories=set(part);J=loss_energy(G,lam,part)
        if len(categories)==1:continue
        SG=G*np.equal.outer(part,part);sq=sqrt_psd(G)
        upper=np.trace(G+SG).real-2*np.linalg.svd(sq@sqrt_psd(SG),compute_uv=False).sum()
        avg=np.mean([signed_error(G,[bits[c] for c in part]) for bits in itertools.product([-1,1],repeat=len(categories))])
        assert J/(1+delta)<=2*avg+2e-12
        assert upper<=J/(1-delta)+2e-12
        assert 2*avg<=upper+3e-12
        count+=1
print('PASS independent Hilbert-Schmidt and binary-duality controls for',count,'finite partition cases')
# Feasible upper measurement for a mixed-state reference and nonmetric costs.
L=np.array([.23,.02,.14,.27,.34]); label=(0,0,1,2,3); f=[0,1,1,2]
cost=np.array([[0.,1.,6.],[4.,0.,3.],[7.,0.,2.],[5.,2.,0.]])
H=rng.normal(size=(5,5))+1j*rng.normal(size=(5,5));H=(H+H.conj().T)/2
H*=np.not_equal.outer(label,label);H/=np.linalg.norm(H,2)
K=np.zeros((5,5),complex);co=0
for a,b_ in itertools.combinations(range(5),2):
    la,lb=label[a],label[b_]
    if f[la]==f[lb]:continue
    pa,pb=L[a],L[b_];u,v=cost[la,f[lb]],cost[lb,f[la]]
    co+=abs(H[a,b_])**2*u*v/(u*pa+v*pb)
    K[a,b_]=H[a,b_]/(np.sqrt(pa)+np.sqrt(pb))*(u*np.sqrt(pa)-v*np.sqrt(pb))/(u*pa+v*pb)
    K[b_,a]=-K[a,b_].conjugate()
dec=[]
for t0 in [.001,.0003,.0001,.00003]:
    A=expm(t0*K)@sqrt_psd(np.diag(L)+t0*H)
    risk=sum(cost[label[b_],f[label[a]]]*abs(A[a,b_])**2 for a in range(5) for b_ in range(5))
    dec.append(abs(risk/t0**2-co)/co)
assert dec[-1]<4e-4 and dec[-1]<dec[0]/10
print('PASS directed-cost mixed-state asymptotic construction for a shared best decision')
# Quadratic upper slack in the perturbation of each pair coordinate, and
# the conservative fractional-gap bound used in the spectral-tail theorem.
s0,u0,v0,b0=Reals('s0 u0 v0 b0')
for hypotheses in ([s0>=0,s0<=1,u0>=0,u0<=1,v0>=0,v0<=1,
                     (u0+s0)*(v0+s0)-u0*v0>2*s0+s0*s0],
                    [s0>=0,s0<=1,b0>=0,s0*s0+b0*(2*s0+s0*s0)>(1+3*b0)*s0]):
    solver=SolverFor('QF_NRA');solver.add(*hypotheses);assert solver.check()==unsat
print('PASS spectral-tail scalar envelope for every coordinate pair')
