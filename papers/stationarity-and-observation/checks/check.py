from fractions import Fraction as Q

# Coefficient recurrence T_(m+1) = 2z T_m - T_(m-1).
prev, cur = [1], [0, 1]
coeffnorm = []
for m in range(1, 7):
    coeffnorm.append(sum(map(abs, cur[1:])))
    new = [0] + [2*a for a in cur]
    for i, a in enumerate(prev):
        new[i] -= a
    prev, cur = cur, new
assert coeffnorm == [1, 2, 7, 16, 41, 98]
# The stopped optimum is 1/2, while every fixed horizon costs at most 1/4.
for n in range(1, 70):
    fixed = (1 - Q(2, 2**n))/n
    assert fixed <= Q(1, 4)
    stopped = 1 - 1 / (2*(1-Q(1,2**n)))
    if n >= 3:
        assert stopped > Q(1,4)
print('Cycle coefficients 1, 2, 7, 16, 41, 98. Fixed-horizon substitution rejected.')
