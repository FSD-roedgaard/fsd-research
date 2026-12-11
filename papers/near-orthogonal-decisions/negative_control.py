"""Detect swapping label masses in the two-directional tangent cost."""
from fractions import Fraction

p, q = Fraction(1,3), Fraction(2,3)
u, v = Fraction(4), Fraction(1)
h = Fraction(1)
correct = u*v*h*h/(u*p+v*q)
mutated = u*v*h*h/(u*q+v*p)
# The weighted binary Helstrom formula yields the Taylor coefficient below by rationalization.
normal = u*p + v*q
from_binary_norm = 2*u*v*h*h/(normal+normal)
assert correct == from_binary_norm == 2
assert mutated == Fraction(4,3) and mutated != from_binary_norm
print("Rejected swapped mass-cost assignments: mutated coefficient 4/3 versus binary optimum 2.")
