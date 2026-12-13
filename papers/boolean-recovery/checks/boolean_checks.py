"""Exact squared trace residuals, full truth tables and the sharp interpolation."""
import sympy as s
import numpy as np
from itertools import product
q,z,a,b,c,L,D=s.symbols("q z a b c L D")
expr=(q-z)**2*a+4*z*(q-z)*b+4*z*z*c-q*((q-1)*a+2*b-2*L)
assert s.expand(expr-2*z*z*(a-3*b+2*c)-2*q*L-(q-2*q*z-z*z)*(a-2*b))==0
for r in range(2,24):
 g=s.sqrt(s.Rational(r-1,r))
 gamma=r*g-(r-1)
 assert s.simplify(g-gamma*(1+g))==0
 assert s.simplify((r-1)*(1-2*gamma)-gamma**2)==0
 assert s.simplify(r*(1+g)*(1-g)/2-s.Rational(1,2))==0
print('PASS exact trace identity and 22 contact coefficients')
def signed(rows,d):
 return np.array([[[v[i]*v[j] for j in range(d)] for i in range(d)] for v in rows])
def law(R,F):
 n=len(R)
 r=n.bit_length()-1
 trace=np.trace(R,axis1=-2,axis2=-1).real.sum()
 def bias(f):
  return np.abs(np.linalg.eigvalsh(np.einsum('x,xij->ij',f,R))).sum()/trace
 a=sum((1-bias(1-2*((np.arange(n)>>i)&1)))/2 for i in range(r))
 errors=np.array([(1-bias(f))/2 for f in F])
 assert np.min(errors)>-1e-9
 slack=(1+np.sqrt(1-1/r))*a-errors
 assert min(slack)>-1e-9
 return np.where(abs(slack)<1e-9)[0]
rng=np.random.default_rng(202612)
count=0
for r in [2,3]:
 N=1<<r;d=N//2
 F=np.array(list(product([1,-1],repeat=N)))
 parity=np.array([(-1)**x.bit_count() for x in range(N)])
 V=np.zeros((N,d))
 loc={x:j for j,x in enumerate(np.where(parity==1)[0].tolist())}
 for x in range(N):
  if x in loc:V[x,loc[x]]=1
  else:
   for i in range(r):V[x,loc[x^(1<<i)]]=(-1)**((x%(1<<i)).bit_count())/np.sqrt(r)
 R=signed(V,d)
 for w in (0.,.2,.99):
  P=np.zeros((N,d+N,d+N))
  P[:,:d,:d]=(1-w)*R
  P[np.arange(N),d+np.arange(N),d+np.arange(N)]=w
  hit=law(P,F)
  assert len(hit)==2 and np.array_equal(abs(F[hit]@parity),[N,N])
 for repeat in range(45):
  h=rng.integers(2,9);m=rng.integers(1,4)
  R=[]
  for x in range(N):
   U=rng.normal(size=(h,m))+1j*rng.normal(size=(h,m))
   R.append((10**rng.uniform(-2,2))*np.einsum('ij,kj->ik',U,U.conj()))
  law(np.array(R),F)
  count+=len(F)
 print("PASS all",len(F),"truth tables on three flagged contacts with only parity and its complement tight at",r,"bits")
print("PASS numerical arbitrary-prior pure and mixed tests",count)
# The three weighted rank-one signals disprove a sufficient trace relaxation.
u=s.Matrix([s.sqrt(s.Rational(11,20)),s.sqrt(s.Rational(9,20))])
v=s.Matrix([u[0],-u[1]])
w=s.Matrix([0,1])
E=u*u.T+v*v.T; O=w*w.T;Y=s.eye(2)
assert s.simplify(s.Rational(10,11)*E+s.Rational(2,11)*O-Y)==s.zeros(2)
S=E+O
assert s.trace((S-Y)*(S-2*Y))==-s.Rational(9,50)
print("PASS exact failure of the two-group trace relaxation without the two-group premise")

