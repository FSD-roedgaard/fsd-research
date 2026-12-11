"""Finite arithmetic tests for the unrestricted lower bound's matching constructions."""
from itertools import combinations
from math import comb
import json


def wt(x):
    return bin(x).count("1")


def inner(x, mask):
    return wt(x & mask) % 2


def sums(generators, r):
    current = {0}
    for _ in range(r):
        current |= {u ^ g for u in current for g in generators}
    return current


def cover(n, reachable):
    universe = set(range(1 << n))
    missed = universe - reachable
    basis = []
    while missed:
        options = [(len(missed.intersection(x ^ v for x in missed)), v) for v in universe]
        size, v = min(options)
        assert size * len(universe) <= len(missed) ** 2
        basis.append(v)
        missed &= {x ^ v for x in missed}
    covered = {0}
    for v in basis:
        assert v not in covered
        covered |= {v ^ x for x in covered}
    assert {u ^ v for u in covered for v in reachable} == universe
    return basis


def interferometer(x, a, b):
    # Unnormalized Hadamard amplitudes multiplied by two after phase kickback.
    phase_a, phase_b = 1 - 2 * inner(a, x), 1 - 2 * inner(b, x)
    amplitudes = [phase_a + phase_b, phase_a - phase_b]
    out = inner(a ^ b, x)
    assert abs(amplitudes[out]) == 2 and amplitudes[1 - out] == 0
    return out


def run():
    general_covers = 0
    for n in range(1, 4):
        nonzero = range(1, 1 << n)
        for count in range(len(nonzero) + 1):
            for generators in combinations(nonzero, count):
                for r in range(4):
                    cover(n, sums(generators, r))
                    general_covers += 1
    general_pairs = sum(1 for n in range(1, 5) for a in range(1 << n)
                        for b in range(1 << n) for x in range(1 << n)
                        if interferometer(x, a, b) == inner(a ^ b, x))
    checks = []
    for t in (1, 2):
        n = 4 * t + 1
        full = (1 << n) - 1
        assert 2 * sum(comb(n, j) for j in range(2 * t + 1)) == 1 << n
        for q in range(1 << n):
            complement = wt(q) > 2 * t
            rem = (full ^ q) if complement else q
            active = [1 << j for j in range(n) if rem & (1 << j)]
            if len(active) % 2:
                active.append(0)
            assert len(active) // 2 <= t
            for x in range(1 << n):
                answer = inner(full, x) if complement else 0
                for a, b in zip(active[::2], active[1::2]):
                    answer ^= interferometer(x, a, b)
                assert answer == inner(q, x)
        checks.append(dict(n=n, t=t, input_mask_pairs=(1 << (2 * n))))
    c = sums((7, 9, 18), 3)
    assert len(c) == 8 and max(min(wt(q ^ w) for w in c) for q in range(32)) == 1
    return dict(general_greedy_covers=general_covers, phase_pair_checks=general_pairs,
                exact_one_bit_family=checks, classical_n5_t1_cache_basis=[7, 9, 18],
                status="PASS")


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
