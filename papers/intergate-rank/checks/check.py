"""Exact controls for full dependency rank and a deliberately invalid squared constant."""
from fractions import Fraction
from itertools import product
from collections import Counter
import json


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            index = row.bit_length()
            if index not in basis:
                basis[index] = row
                break
            row ^= basis[index]
    return len(basis)


def schedule_table(rows):
    # W(c)=4^k E[2^(-T)] by direct branching on the last gate.
    values = [1]
    for left, right in rows:
        descend = [sum(values[c ^ t] for t in (0, left, right, left ^ right))
                   for c in range(len(values))]
        values = [2 * value for value in values] + descend
    return values


def walsh(values):
    out = list(values)
    step = 1
    while step < len(out):
        for offset in range(0, len(out), 2 * step):
            for i in range(offset, offset + step):
                out[i], out[i+step] = out[i]+out[i+step], out[i]-out[i+step]
        step *= 2
    return out


def degree(values):
    coeff = list(values)
    step = 1
    while step < len(coeff):
        for i in range(len(coeff)):
            if i & step:
                coeff[i] ^= coeff[i ^ step]
        step *= 2
    return max((i.bit_count() for i, value in enumerate(coeff) if value), default=0)


def verify_lift(rows, mask, weight, r):
    # Give every gate two private raw inputs, making expansion frequencies distinct.
    output = []
    for x in range(1 << (2*len(rows))):
        gates = 0
        for j, (a, b) in enumerate(rows):
            u = (x >> (2*j)) ^ (a & gates).bit_count()
            v = (x >> (2*j+1)) ^ (b & gates).bit_count()
            gates |= (u & v & 1) << j
        output.append((gates & mask).bit_count() & 1)
    d = degree(output)
    assert d <= r + 2
    numer = sum(abs(value) for value in walsh(1-2*b for b in output))
    assert numer == (1 << len(rows)) * weight
    return d


def all_schedules(k):
    counts = Counter()
    maxima = {}
    checks = 0
    max_degree = {}
    for index, rows in enumerate(product(*(tuple(product(range(1 << j), repeat=2))
                                            for j in range(k)))):
        r = rank(t for pair in rows for t in pair)
        table = schedule_table(rows)
        for c, w in enumerate(table):
            assert w*w*24**r <= (4**k)**2 * 17**r
            counts[r] += 1
            maxima[r] = max(maxima.get(r, 0), w)
            # All circuits for k≤3 and an unspecialized deterministic sample for k=4.
            if k <= 3 or (index % 17 == 0 and c in (index % 16, 15)):
                d = verify_lift(rows, c, w, r)
                max_degree[r] = max(d, max_degree.get(r, 0))
                checks += 1
    return {"schedules": sum(counts.values()), "raw_walsh_and_degree_tests": checks,
            "by_rank": {str(r): {"count": counts[r], "largest_normalized_mass": str(Fraction(maxima[r], 4**k)),
                                  "largest_degree_tested": max_degree.get(r)} for r in sorted(counts)}}


def bent_control():
    for d in range(3, 9):
        m = 1 << d
        values = [((x & y).bit_count() + (x == m-1)) & 1 for x in range(m) for y in range(m)]
        assert set(map(abs, walsh(1-2*t for t in values))) == {m}
        assert degree(values) == d
    return [3, 4, 5, 6, 7, 8]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O, checks require assertions')
    tables = {str(k): all_schedules(k) for k in range(5)}
    # h = ab + (c + ab)d has k=2, r=1 and normalized mass 3/4.
    # Its actual norm A(h) = 3 contradicts a squared factor of 1/2.
    rows = [(0, 0), (1, 0)]
    mass = schedule_table(rows)[3]
    assert mass == 12 and rank(t for pair in rows for t in pair) == 1
    assert verify_lift(rows, 3, mass, 1) == 3
    assert 2 * mass**2 > 16**2
    print(json.dumps({"topologies": tables, "bent_half_dimensions": bent_control(),
                      "rejected_squared_factor": "1/2"}, indent=2, sort_keys=True))
