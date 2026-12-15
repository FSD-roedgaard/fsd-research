"""Exact scalar coefficient audit. Uses independent symbols for every inner product."""
import sympy as s
if not __debug__:raise RuntimeError("Use assertions.")
g,h,m,b,d,L,K,V,G=s.symbols('g h m b d L K V G')
r=1/(1-g**2)
c=1+g
q=r-1
a=g/c
l=q-a
t=1/g-1
Z=m-3*b+2*d
z=m-b+L
def check(label,expr):
    assert s.cancel(expr)==0,label
    print("PASS",label)
first=Z+q/a**2*L+2*K*(l/a*b+(2+K)*d)
norm=l**2*m+4*a*l*(1+K)*b+4*a**2*(1+K)**2*d
check('Cauchy expansion',(norm-q*(r*m-2*z))/(2*a*a)-first)
# V^2, VG and G^2 stand for the real Gram entries. Check their coefficients.
base=-V**2+2*r*c**2*(h-1)*G**2-2*t*(V-G)*G-r*c**2*(h-1)*(1+1/(h*g**2))*G**2
check('matching square',base+r/(r-h)*((2-c*h)*G-V)**2-h/(r-h)*(V-(r*(2-c*h)+(r-h)*t)/h*G)**2)
check('no matches',base.subs({V:(2-c*r)*G,h:r}))
second=-Z/(2*g)+K*(r*c*b+t*(b-d))+K**2*d+(r*c**2/2-1-t/2)*L
check('summation',b-d+K**2*d+(r*c**2/2-1)*L+r*c*K*b-(m-b)/2+t/2*(2*(1+K)*(b-d)-z)-second)
check('cancellation',first+2*g*second-2*g*c/(1-g)*(L+K*b)-2*c*(K+K**2)*d)
for n in range(2,20):
    err=(1-s.sqrt(1-s.Rational(1,n)))/2
    check('cube n = %d'%n,(n+s.sqrt(n*(n-1)))*err-s.Rational(1,2))
