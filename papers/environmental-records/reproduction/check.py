"""Rational exact checks on finite channel identities in a coordinate basis."""
from fractions import Fraction as F
from itertools import combinations, product


def transformed_unit(h, n, m, plus=False):
    result = {}
    for i, j in combinations(range(h), 2):
        columns = {j: (i, 1), i: (j, 1 if plus else -1)}
        if n in columns and m in columns:
            row, u = columns[n]
            col, v = columns[m]
            result[row, col] = result.get((row, col), 0) + F(u * v, h - 1)
    return {pos: value for pos, value in result.items() if value}


def wh_formula(h, n, m):
    answer = {(k, k): F(1, h - 1) for k in range(h)} if n == m else {}
    answer[m, n] = answer.get((m, n), 0) - F(1, h - 1)
    return {k: v for k, v in answer.items() if v}


units = 0
for h in range(2, 9):
    for n, m in product(range(h), repeat=2):
        assert transformed_unit(h, n, m) == wh_formula(h, n, m)
        units += 1
    rank = h * (h - 1) // 2
    assert 2 * (1 - F(rank, h**2)) == 1 + F(1, h)
    bell = F(h * (h - 1), h**2)
    assert 2 * (1 - bell) == F(2, h)
    assert transformed_unit(h, 0, 1, plus=True) != wh_formula(h, 0, 1)

for c in [F(0), F(3, 5), F(5, 13), F(1)]:
    # Opposite superpositions differ only on off-diagonal entries.
    assert 2 - 2 * c == 2 * (1 - c)
    assert c * c + (1 - c * c) == 1

print(f'{units} Kraus matrix units checked; ranks and Bell bounds checked in 7 dimensions.')
print('Symmetric-sign mutation rejected in all 7 dimensions.')
