from fractions import Fraction as Q


delta, r = Q(1,4), Q(1,2)
for n in range(2,11):
    # Exact event masses under the singleton-anchored sharpness family.
    full = r-delta*(1-Q(1,n))
    empty = 1-full-delta
    assert full+(n-1)*delta/n == r
    assert (abs(full-r)+abs(empty-(1-r))+delta)/2 == delta
    assert r+delta-full == (2-Q(1,n))*delta
# Two-chain past-closed restriction: top alone sees q^2 instead of q.
q=Q(2,3)
assert q*q != q
print('Singleton calibration checked for antichains of sizes 2 through 10. Upper-singleton restriction of the seed law fails.')

# Path endpoint tables and determinant checks.
a,b,c,d=1,1,1,0
for n in range(2,20):
    assert abs(a*d-b*c)==1
    a,b,c,d=a+b,a,c+d,c
