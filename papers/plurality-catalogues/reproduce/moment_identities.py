"""Enumerate actual four-sets to test the conditional moment formulas independently."""
from itertools import combinations, product
from math import comb
from ternary_moments import rows

def check():
    checks = 0
    for n in range(13, 19):
        m, d = divmod(n, 3)
        cells = [m + (i < d) for i in range(3)]
        symbols = [i for i, size in enumerate(cells) for _ in range(size)]
        qs = []
        for q in combinations(range(n), 4):
            counts = [sum(symbols[x] == i for x in q) for i in range(3)]
            qs.append((sum(1 << x for x in q), max(counts) - 2))
        for k in range(2, min(17, n + 1)):
            for u in product(*(range(size + 1) for size in cells)):
                if sum(u) != k:
                    continue
                mask = sum(((1 << u[i]) - 1) << sum(cells[:i]) for i in range(3))
                counts = [0] * 5
                for q, g in qs:
                    if g:
                        z = bin(q & mask).count('1')
                        for j in range(1, z + 1):
                            counts[j] += g * comb(z, j)
                r2, r3, r4 = rows(k, d, n, u)[-3:]
                d1 = k * sum(comb(v, 3) for v in cells)
                d1 += sum(x * ((n - 4) * comb(v - 1, 2) - 2 * comb(v - 1, 3))
                          for x, v in zip(u, cells))
                d2 = (k - 1) * sum(x * comb(v - 1, 2) for x, v in zip(u, cells)) + r2
                assert counts[1:] == [d1, d2, r3, r4], (n, k, u)
                checks += 1
    print('PASS direct conditional sums for every feasible occupancy at n=13,...,18, k=2,...,min(16,n):', checks)

if __name__ == '__main__':
    check()
