"""Detect an erroneously strengthened spectral margin on a one-dimensional record."""
from fractions import Fraction

small = Fraction(1,4)
wrong = Fraction(2,3)
optimum = 1-small
competing = (1-wrong)*(1-small) + wrong*small
excess = optimum-competing
leakage = wrong
assert (1-2*small)*leakage == excess == Fraction(1,3)
assert (1-small)*leakage > excess
print("Rejected replacing the margin 1-2e by 1-e on an exact binary record.")
