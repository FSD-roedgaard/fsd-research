from fractions import Fraction as Q
from itertools import product

# Exact posterior-moment check for g(z) = z^2 on two equally weighted cells.
grid = [Q(j, 4) for j in range(-4, 5)]
count = 0
for biases in product(grid, repeat=4):
    coarse = [(biases[i] + biases[i + 1]) / 2 for i in (0, 2)]
    e0 = (1 - sum(map(abs, coarse)) / 2) / 2
    e1 = (1 - sum(map(abs, biases)) / 4) / 2
    loss = sum(x*x for x in biases) / 4 - sum(x*x for x in coarse) / 2
    assert loss >= 0
    if e0:
        assert loss >= 2 * e0 * (1 - e1/e0)**2
    count += 1
# Exact exponentiated fivefold directed-KL counterexample.
assert Q(16, 3) < Q(49, 9)
print(f'{count} two-cell laws passed. Directed-divergence extension fails since 48 < 49.')
