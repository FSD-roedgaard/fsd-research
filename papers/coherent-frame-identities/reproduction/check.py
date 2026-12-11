"""Exact comparison of squared Haar moment entries with the two-eigenvalue blocks."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod


def multiindices(d, s):
    return (v for v in product(range(s + 1), repeat=d) if sum(v) == s)


def weight(t):
    return prod(map(factorial, t))


checks = 0
for d, s in product(range(2, 6), range(1, 5)):
    D = comb(d + s - 1, s)
    denominator = D * (d + s)
    for alpha in multiindices(d, s):
        for a in range(d):
            gamma = tuple(v - (j == a) for j, v in enumerate(alpha))
            for b in range(d):
                beta = tuple(v + (j == b) for j, v in enumerate(gamma))
                if min(beta) < 0:
                    continue
                tau = tuple(v + (j == b) for j, v in enumerate(alpha))
                haar = F(factorial(d - 1) * weight(tau), factorial(d + s))
                entry2 = haar**2 * F(factorial(s)**2, weight(alpha) * weight(beta))
                numerator = (gamma[a] + 2)**2 if a == b else (gamma[a] + 1) * (gamma[b] + 1)
                assert entry2 == F(numerator, denominator**2)
                checks += 1
                if a != b:
                    assert entry2 != F(0)  # treating the block as diagonal must fail
print(f'{checks} squared Haar-block entries checked; deleting off-diagonals rejected.')
