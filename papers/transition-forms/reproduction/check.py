"""Traceless qubit coordinates in the Pauli basis, exact integer pairings."""
from itertools import combinations, permutations

# Orthogonal pairs in Z and X eigenbases.
# In each basis y^* (b_x X + b_y Y + b_z Z) x has real and imaginary parts.
# Common nonzero normalizations and signs do not affect real row rank.
z_rows = [(1, 0, 0), (0, 1, 0)]
x_rows = [(0, 0, 1), (0, -1, 0)]


def det3(rows):
    value = 0
    for cols in permutations(range(3)):
        inversions = sum(cols[i] > cols[j] for i, j in combinations(range(3), 2))
        value += (-1)**inversions * rows[0][cols[0]] * rows[1][cols[1]] * rows[2][cols[2]]
    return value


def positive(rows):
    return any(det3(minor) for minor in combinations(rows, 3))


assert positive(z_rows + x_rows)
assert not positive(z_rows + z_rows)
print('Two distinct Pauli bases span all three real directions; duplicate-basis mutation rejected.')
