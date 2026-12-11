from itertools import combinations
from fractions import Fraction
from math import comb
sites=range(1,16)
triples=list(map(frozenset,combinations(sites,3)))
lines=[h for h in triples if __import__('functools').reduce(int.__xor__,h)==0]
assert len(lines)==35
max_fixed=max(sum(line<=set(q) for line in lines) for q in combinations(sites,7))
assert max_fixed==7
adaptive=comb(6,2)
assert adaptive==15 and Fraction(adaptive,35)>Fraction(max_fixed,35)
print('35 blocks; best fixed seven queries 7/35; adaptive formula 15/35')
