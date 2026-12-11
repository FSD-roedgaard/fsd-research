"""Exact truth tables, ANF degrees, and unnormalized Walsh spectra."""
import itertools
import json
from functools import lru_cache


def pop(x):
    return bin(x).count("1")


def walsh(values):
    a = list(values)
    stride = 1
    while stride < len(a):
        for start in range(0, len(a), 2 * stride):
            for i in range(start, start + stride):
                x, y = a[i], a[i + stride]
                a[i], a[i + stride] = x + y, x - y
        stride *= 2
    return a


@lru_cache(maxsize=None)
def spectrum(m, truth):
    count = 1 << m
    bits = [(truth >> i) & 1 for i in range(count)]
    transform = walsh(1 - 2 * x for x in bits)
    for j in range(m):
        for i in range(count):
            if i & (1 << j):
                bits[i] ^= bits[i ^ (1 << j)]
    degree = max((pop(i) for i, b in enumerate(bits) if b), default=0)
    return degree, sum(abs(z) for z in transform), max(abs(z) for z in transform)


def two_gates(m):
    n = 1 << m
    raw = [sum(((pop(x & a) + c) % 2) << x for x in range(n)) for a in range(n) for c in (0, 1)]
    cases = [0, 0]
    cubic = set()
    sharp_spectra = [0, 0]
    for a, b in itertools.combinations_with_replacement(raw, 2):
        gate = a & b
        # Keep separate labels for syntactically distinct affine input choices.
        extended = [(value ^ (gate if g else 0), g) for g in (0, 1) for value in raw]
        for (c, g), (d, j) in itertools.combinations_with_replacement(extended, 2):
            dependency = int(bool(g or j))
            for first_in_output in (0, 1):
                if not (dependency or first_in_output):
                    continue  # First gate is dead before normalizing.
                truth = (c & d) ^ (gate if first_in_output else 0)
                degree, norm_numer, max_walsh = spectrum(m, truth)
                cap = (3 if dependency else 4) * n
                assert norm_numer <= cap
                assert all((4 * z) % n == 0 for z in (max_walsh, norm_numer))
                if degree > 2:
                    assert dependency and 2 * max_walsh >= n
                    cubic.add(truth)
                cases[dependency] += 1
                sharp_spectra[dependency] += (norm_numer == cap)
    return {"raw_bits": m, "flat_count": cases[0], "chain_count": cases[1],
            "flat_sharp": sharp_spectra[0], "chain_sharp": sharp_spectra[1],
            "distinct_represented_cubics_before_output_affine": len(cubic)}


def sharp(r, t):
    m = 4 * r + 2 * t
    values = []
    for x in range(1 << m):
        val = 0
        for i in range(r):
            chunk = (x >> (4 * i)) & 15
            a, b, c, d = ((chunk >> j) & 1 for j in range(4))
            ab = a & b
            val ^= ab ^ ((c ^ ab) & d)
        val ^= sum(((x >> (4 * r + 2 * j)) & 3) == 3 for j in range(t)) % 2
        values.append(1 - 2 * val)
    spec = walsh(values)
    assert sum(map(abs, spec)) == (1 << m) * 3**r * 2**t
    return {"rank": r, "independent_products": t, "raw_bits": m, "gates": 2*r+t,
            "exact_spectral_norm": 3**r * 2**t, "max_walsh_numerator": max(map(abs, spec))}


def bent(d):
    values = []
    for x in range(1 << d):
        cubic = (x & 7) == 7
        for y in range(1 << d):
            output = (pop(x & y) % 2) ^ cubic
            shifted = y ^ int((x & 6) == 6)
            assert (pop(x & shifted) % 2) == output
            values.append(1 - 2 * output)
    assert set(map(abs, walsh(values))) == {1 << d}
    return {"half_dimension": d, "raw_assignments": 1 << (2*d), "all_walsh_magnitudes": 1 << d}


if __name__ == "__main__":
    print(json.dumps({
        "exhaustive_two_gate_reduced_wirings": [two_gates(m) for m in (1, 2, 3)],
        "enumeration_conventions": "unordered gate operands, constants included, output modulo a raw affine shift, syntactically dead gates removed",
        "sharp_rank_examples": [sharp(r,t) for r,t in ((1,0),(1,1),(1,2),(2,0),(2,1),(3,0))],
        "bent_truth_tables": [bent(d) for d in range(3,9)],
    }, indent=2))
