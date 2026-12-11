"""Verify the explicit 38-slot binary design on 20 labels and one deletion."""
from itertools import combinations
from fractions import Fraction

reorder = [2, 13, 0, 5, 4, 3, 10, 19, 8, 9, 18, 11, 12, 1, 15, 14, 7, 17, 6, 16]
residues = {i * i % 19 for i in range(1, 19)}
columns = [{19} | {(a + r) % 19 for r in residues} for a in range(19)]
columns += [{reorder[i] for i in column} for column in list(columns)]
for n in (19, 20):
    labels = set(range(n))
    types = {min(tuple(sorted(col & labels)),tuple(sorted(labels-col))) for col in columns}
    counts = {}
    for k in (2, 4, 6):
        values = []
        for item in combinations(labels, k):
            subset = set(item)
            pattern = [len(col & subset) for col in columns]
            good = {2: {1}, 4: {0,4}, 6: {0,3,6}}[k]
            values.append(sum(s in good for s in pattern))
        counts[k] = (min(values),max(values))
    assert counts[2] == (20,20)
    assert len(types) <= 33
    assert Fraction(2+counts[4][0],40) >= Fraction(1,16)
    assert Fraction(2+counts[6][0],40) >= Fraction(1,16)
    print(n,len(types),counts[2],Fraction(2+counts[4][0],40),Fraction(2+counts[6][0],40))
