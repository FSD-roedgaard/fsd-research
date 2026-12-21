"""Integer, outward-rounded enclosures. Standard Python, no floating point.
Check a singular Gram example with two noncommuting matrix coefficients.
The input is the unnormalized Gram Q ⊗ A + (I-Q) ⊗ B for Q=J_6/6.
The checks evaluate the proved inequalities, not conversely.
"""
from math import isqrt
if not __debug__: raise RuntimeError("assertions required")
S=10**42
def box(x):return x if isinstance(x,I) else I(x*S,x*S)
class I:
 def __init__(self,l,r):
    assert type(l) is int and type(r) is int and l<=r
    self.l,self.r=l,r
 def __neg__(self):return I(-self.r,-self.l)
 def __add__(self,x):x=box(x);return I(self.l+x.l,self.r+x.r)
 __radd__=__add__
 def __sub__(self,x):return self+(-box(x))
 def __rsub__(self,x):return -self+x
 def __mul__(self,x):
    x=box(x);v=[a*b for a in (self.l,self.r) for b in (x.l,x.r)]
    return I(min(v)//S,-((-max(v))//S))
 __rmul__=__mul__
 def __truediv__(self,x):
    x=box(x);assert x.l>0
    return self*I(S*S//x.r,-((-S*S)//x.l))
 def __rtruediv__(self,x):return box(x)/self
 def __repr__(self):
    return '[%d,%d] / 10^15'%(self.l//10**27,-((-self.r)//10**27))
def rt(x):
    x=box(x);assert x.l>=0
    lo=isqrt(x.l*S);hi=isqrt(x.r*S)+1
    assert lo*lo<=x.l*S and hi*hi>x.r*S
    return I(lo,hi)
def sq(x):return x*x
def pos(x):assert box(x).l>0,x
def residual(x):
    x=box(x);assert x.l<=0<=x.r and x.r-x.l<10**15,x
def mat(a,b,c,d):return list(map(box,(a,b,c,d)))
def add(x,y):return [a+b for a,b in zip(x,y)]
def mul(x,c):return [a*c for a in x]
def sub(x,y):return add(x,mul(y,-1))
def mm(x,y):
 a,b,c,d=x; e,f,g,h=y
 return [a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]
def hs(x):return sum(sq(a) for a in x)
def tr(x):return x[0]+x[3]
def root(x):
 a,b,c,d=x
 v=rt(a*d-b*c)
 z=mul(add(x,mat(v,0,0,v)),1/rt(a+d+2*v))
 for y in sub(mm(z,z),x):residual(y)
 return z
def diag(p):return mul(add(p[0],mul(p[1],5)),box(1)/6)
def off(p):return hs(sub(p[0],p[1]))*5/6
def weighted(T,p):return sum(n*tr(mm(T,mm(x,x))) for n,x in zip([1,5],p))
def pair(x,y):return tr(mm(x,y))
A=mat(25,5,5,1); B=mat(1,-1,-1,1); Id=mat(1,0,0,1)
D=mat(5,0,0,1)
for x in sub(D,diag([A,B])):residual(x)
H=root(D);F=[root(x) for x in [A,B]]
t=box(1)/4; u=rt(1-t);beta=1-u
R=[root(add(mul(D,1-t),mul(x,t))) for x in [A,B]]
Z=[mul(sub(x,H),1/t) for x in R]
L=mul(diag(Z),-1)
Y=[sub(add(H,z),f) for z,f in zip(Z,F)]
M=diag(Y);W=[add(y,mul(z,u)) for y,z in zip(Y,Z)]
T=[2*x/(H[(j//2)*3]+H[(j%2)*3]) for j,x in enumerate(L)]
pos(hs(sub(mm(T,H),mm(H,T))))
pos(hs(sub(mm(L,T),mm(T,L))))
l,d,b=6*hs(L),6*hs(M),6*pair(L,M)
a,r,w,e=map(off,[Z,Y,W,F])
residual(t*weighted(T,Z)-2*l)
residual(weighted(T,[sub(y,z) for y,z in zip(Y,Z)])-2*(l+b))
residual(d+w-(1+u)*weighted(T,Y)-weighted(sub(Id,T),W)-u*u*(1+u)*l/(1-u))
residual(w-(1+u)*r-u*(1+u)*a+u*e)
pos(u*u*a+(1-u)*w-r-u*d)
pos((1+u)*a-(1-u)*e-(1+u)*r-2*d)
# Every compressed Gram of size three splits into the mean of A,B and two B's.
B3=box(5)*box(2)/3*hs(sub(root(mul(add(A,B),box(1)/2)),F[1]))
pos(B3-a)
print("Mixed singular block example, N=6 k=3. Exact rational enclosures")
print("||[T,H]||^2 in one block",hs(sub(mm(T,H),mm(H,T))))
print("||[T,L]||^2 in one block",hs(sub(mm(T,L),mm(L,T))))
print("Compression slack B(3)-a",B3-a)
print("All tested equalities enclose zero within width below 1e-27.")
upper=sq(1+(rt(5*(6-sq(beta)))-5*beta)/6)
lower=sq(1+rt(box(2)/3))
strong=sq(1+(rt(sq(beta)+box(24)*u/5)-beta)*5/12)
for x in [upper-strong,lower-upper]:pos(x)
print("Simplex lower C(6,2)",lower)
print("Quadratic upper C(6,3)",upper)
print("Certified separation using quadratic",lower-upper)
print("Stronger upper from the remark",strong)
print("PASS")
