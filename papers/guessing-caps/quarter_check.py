#!/usr/bin/env python3
"""Exact integer checks of the quarter-cap projection via realification."""
from itertools import product
from platform import python_version


def multiply(left, right):
    columns = list(zip(*right))
    return [[sum(a * b for a, b in zip(row, col) if a and b) for col in columns] for row in left]


def diagonal_add(matrix, diagonal):
    return [[value + (diagonal if i == j else 0) for j, value in enumerate(row)]
            for i, row in enumerate(matrix)]


def scale(matrix, scalar):
    return [[value * scalar for value in row] for row in matrix]


def check(directions, a, c, denominator):
    r, n = directions, 1 << directions
    assert sum(x * x for x in a) == sum(x * x for x in c) == denominator ** 2
    assert sum(x * y for x, y in zip(a, c)) == 0
    zeros = lambda: [[0] * (2 * n) for _ in range(2 * n)]
    left, right = zeros(), zeros()
    for x, i in product(range(n), range(r)):
        y = x ^ (1 << i)
        sign = (-1) ** (bin(x & ((1 << i) - 1)).count('1'))
        parity = (-1) ** bin(y).count('1')
        left[y][x] += a[i] * sign
        left[y + n][x + n] += a[i] * sign
        right[y + n][x] += c[i] * sign * parity
        right[y][x + n] -= c[i] * sign * parity
    assert multiply(left, right) == multiply(right, left)
    # The integer matrix below realifies 4 × denominator² × P.
    projection = multiply(diagonal_add(left, denominator), diagonal_add(right, denominator))
    size_factor = 4 * denominator ** 2
    assert list(zip(*projection)) == list(map(tuple, projection))
    assert multiply(projection, projection) == scale(projection, size_factor)
    assert all(projection[x][x] == denominator ** 2 for x in range(2 * n))
    for i in range(r):
        signed = [[value * (-1 if ((x % n) >> i) & 1 else 1) for x, value in enumerate(row)]
                  for row in projection]
        compressed = multiply(signed, projection)
        factor = (size_factor ** 3 // denominator ** 2) * (denominator ** 2 - a[i] ** 2 - c[i] ** 2)
        assert multiply(compressed, compressed) == scale(projection, factor)
    print(f'r={r}, a={a}/{denominator}, c={c}/{denominator}: projection, diagonal, all {r} coordinate squares PASS')


def main():
    print('Exact integer matrix certificate, Python', python_version())
    for r in range(2, 6):
        v = list(range(1, r + 1))
        d = sum(x * x for x in v)
        columns = [[(d if i == j else 0) - 2 * v[i] * v[j] for i in range(r)] for j in (0, 1)]
        check(r, *columns, d)
    check(4, [1, 0, 0, 0], [0, 1, 0, 0], 1)


if __name__ == '__main__':
    main()
