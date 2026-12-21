"""Independent exact arithmetic for the stated budgets. Python 3."""
from fractions import Fraction as F
from math import ceil
if not __debug__: raise RuntimeError("assertions required")
D=10**8
for n,b,R in [(600000,1200,F(40,9)),(1200000,5200,F(84,9))]:
    theta=F(9*n,10*D)
    m=D*(1-theta)*theta**2/2
    assert m>b and (m-b)**2/(2*m)>20
    assert 2*b*(F(7,36)/R)**2>4
    assert n*(F(1,9)-F(1,162)-F(1,10))>20
    print(n,b,'mean >=',m,'score exponent',2*b*(F(7,36)/R)**2)
for radius,bound in [(F(1,32),91666667),(F(1,8),66666667)]:
    assert ceil(D*(1-2*radius/F(3,4)))==bound
    assert F(3,4)*(1-F(bound-1,D))>2*radius
    print('radius',radius,'minimum',bound,'ratios to caps',F(bound,600000),F(bound,1200000))
print('PASS, preparation counts only')
