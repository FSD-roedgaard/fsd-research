"""Exact polynomial reductions and independent QF_NRA check for the punctured square."""
import sympy as sp
import z3

g,a=sp.symbols('g a')
f=142*g**5+698*g**4+335*g**3-755*g**2-352*g+128
n=73*g**5+292*g**4+100*g**3-338*g**2-128*g+64
d=117*g**4+64*g**3-240*g**2-96*g+64
P=(2-a+g)**2*(1-a*a-g*g)-(1-a*a)*(4*(1-a*a-g*g)+(a-g)**2)
assert sp.factor(sp.discriminant(P,a)-256*g**2*(g-1)**2*(g+1)**3*f)==0
assert sp.gcd(d,f)==1
reduced=sp.rem(n*sp.invert(d,f,g),f,g)
def mod(x): return sp.rem(x,f,g)
assert mod(P.subs(a,reduced))==0 and mod(sp.diff(P,a).subs(a,reduced))==0
assert sp.Poly(f,g).count_roots(sp.Rational(1,4),sp.Rational(63,250))==1
print('PASS SymPy exact quintic root isolation, quartic discriminant, double-root witness.')

g,a,z=z3.Reals('g a z')
f=142*g**5+698*g**4+335*g**3-755*g**2-352*g+128
n=73*g**5+292*g**4+100*g**3-338*g**2-128*g+64
d=117*g**4+64*g**3-240*g**2-96*g+64
root=[4*g>1,250*g<63,f==0]
def impossible(conditions):
    solve=z3.SolverFor('QF_NRA'); solve.add(*conditions)
    assert solve.check()==z3.unsat
u=(a-g)/2
W=1-a*a-g*g
F=(1-u*(1+z))**2-(1-a*a-W*z*z)
impossible(root+[a>=g,W>=0,z>=0,z<=1,F<0])
print('PASS Z3 unrestricted active scalar box upper at the isolated root.')
impossible(root+[a*d==n,z3.Or(2*a<=1,100*a>=51)])
impossible(root+[a*d==n,z*(W+u*u)==u*(1-u),z3.Or(10*z<=1,5*z>=1)])
print('PASS rational witness brackets 1/2<a<51/100, 1/10<z<1/5.')
