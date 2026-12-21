"""Rational bounds in the flat region. Standard Python >=3.10."""
from fractions import Fraction as Q
from itertools import product, permutations, combinations
from math import prod, factorial
if not __debug__:raise SystemExit("Run with assertions enabled")
# All bounds below come from extrema for the entire parameter range.
h=Q(9,5)
assert 2/h**3<1 and (1+Q(3,10)**2/(1-Q(1,4)))/4<1
assert 1/h**2<Q(2,5)
edge=3+3/h**3+1/h**6
assert edge==Q(1883323,531441)
for cost,expected in [(Q(4),341892),(edge,385904)]:
 cutoff=1+(111**3-64)//cost
 assert cutoff==expected and 64+cost*(cutoff-1)<=111**3<64+cost*cutoff
print('Envelope',edge,'and sufficient cutoffs',341892,385904,'PASS')
