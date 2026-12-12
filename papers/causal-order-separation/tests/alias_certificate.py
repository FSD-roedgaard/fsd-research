"""Exact finite cross-checks for 'The first distinguishing causal order'.

Run with Python 3.9 or later. Standard library only. Output JSON on stdout.
No random data, external inputs, package downloads or file writes.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import comb
import json


def require(value, name):
    if not value:
        raise ArithmeticError(name)


def first_odd_return(n):
    # Count signed frequency words by integer convolution, without using
    # the predicted formula for the first odd return or its coefficient.
    walk = {0: 1}
    for degree in range(1, n + 2):
        extended = defaultdict(int)
        for k, count in walk.items():
            for j in (-n, -1, 1, n):
                extended[k + j] += count
        walk = extended
        if degree % 2 and walk[0]:
            return degree, walk[0]
    return None, 0


def bound_ratio(n, m):
    # Integrate t^n(1-t)^m by expanding (1-t)^m, independently of beta.
    integral = sum(F((-1)**j * comb(m, j), n + j + 1) for j in range(m + 1))
    value = 2 * n * (m + 1) * integral
    require(value == F(2*n, comb(n+m+1, m+1)), "beta identity")
    require(0 < value <= F(2, 5), "root does not dominate leaves")
    # Divide the star integral by [kappa_m T^m/(m+1)]^n.
    # The root then lies in [2^-n,1]/[n(m+2)+1].
    lower = (1-value) / (2**n * (n*(m+2)+1))
    upper = (1+value) / (n*(m+2)+1)
    require(0 < lower < upper, "nonpositive normalized star integral")
    return value, lower, upper


def main():
    rows = []
    for n in range(2, 42, 2):
        degree, walks = first_odd_return(n)
        require(degree == n+1, "first odd return differs")
        require(walks == 2*(n+1), "incorrect number of minimal returns")
        require(F(walks, 2**degree * degree) == F(1, 2**n), "cosine integral")
        for m in range(2, 33):
            ratio, lower, upper = bound_ratio(n, m)
            if m == 2 and n in (2, 4, 6, 10, 20, 40):
                rows.append({"N": n, "m": m, "first_odd_degree": degree,
                             "return_multiplicity": walks,
                             "relative_leaf_bound": str(ratio),
                             "normalized_integral_bounds": [str(lower), str(upper)]})
    print(json.dumps({"N_tested": list(range(2,42,2)),
                      "m_tested": list(range(2,33)),
                      "pairs_tested": 20*31,
                      "examples": rows,
                      "scope": "Finite arithmetic checks only."},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
