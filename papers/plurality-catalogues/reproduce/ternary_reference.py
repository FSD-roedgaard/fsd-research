"""Certify that order four is active in the balanced ternary model for n >= 4."""
from fractions import Fraction
from math import comb
from ternary_moments import rho
from ternary_cutoff import positive_differences


def score(n, k):
    m, d = divmod(n, 3)
    v = [m + (i < d) for i in range(3)]
    total = 0
    for i in range(k + 1):
        for j in range(k - i + 1):
            l = k - i - j
            total += ((k - max(i, j, l)) * comb(v[0], i) *
                      comb(v[1], j) * comb(v[2], l))
    return Fraction(total, (k - 1) * comb(n, k))


def gap(m, d, k):
    n = 3 * m + d
    return (score(n, k) - rho(n)) * (k - 1) * comb(n, k) * 3 * comb(n, 4)


for k in range(2, 17):
    for d in range(3):
        for m in range(6):
            if 3 * m + d >= max(k, 4):
                assert gap(m, d, k) >= 0
        assert positive_differences([gap(m, d, k) for m in range(6, 6 + k + 5)])
print("45 residue/order polynomial certificates for the ternary dense reference.")
