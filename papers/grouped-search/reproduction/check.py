"""Exact likelihood mixture in a passive cell, with full labels."""
from fractions import Fraction as F
from itertools import product


def mixture_chi_square(cells, visits, p, a):
    observations = list(product(range(cells), range(2)))
    total = F(0)
    for transcript in product(observations, repeat=visits):
        null = F(1)
        ratios = [F(1) for _ in range(cells)]
        for cell, mark in transcript:
            chance = p if mark else 1 - p
            shifted = p + a if mark else 1 - p - a
            null *= chance / cells
            ratios[cell] *= shifted / chance
        total += null * (sum(ratios) / cells - 1) ** 2
    return total


def formula(cells, visits, p, a):
    increment = a * a / (cells * p * (1 - p))
    return ((1 + increment) ** visits - 1) / cells


cases = 0
for cells, visits, p in product((1, 2, 3, 4), range(4), (F(1, 4), F(1, 2))):
    a = p / 4
    assert mixture_chi_square(cells, visits, p, a) == formula(cells, visits, p, a)
    cases += 1
p, a = F(1, 4), F(1, 8)
assert mixture_chi_square(3, 2, p, a) != formula(3, 2, p, a) * 3
print(f'{cases} exact full-transcript mixtures passed; missing mixture divisor rejected.')
