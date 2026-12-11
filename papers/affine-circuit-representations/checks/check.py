from itertools import combinations

for m in range(1,8):
    one = [(x,y) for x in range(2**m) for y in range(2**m) if bin(x&y).count('1')%2]
    assert len(one) == (2**m-1)*2**(m-1)
    assert len({x for x,y in one}) == 2**m-1
# A two-plane would contain a four-point zero XOR.
n = 4
centers = [1<<i for i in range(n)]
assert all(a^b^c^d for a,b,c,d in combinations([0]+centers, 4))
assert n*(n-1) > (3*n-5) + n
print('Inner-product counts through m=7. Weight-at-most-one counterexample violates additive charging at N=4.')
