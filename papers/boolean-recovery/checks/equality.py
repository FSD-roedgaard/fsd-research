"""Exact integer controls for the signed cube. Run with assertions enabled."""
from itertools import product
from fractions import Fraction as F
import numpy as np
assert __debug__
for k in range(2,9):
    words=list(product([1,-1],repeat=k))
    even,odd=([x for x in words if np.prod(x)==j] for j in (1,-1))
    d=len(even)
    H=np.zeros((d,d),dtype=np.int64)
    I=np.eye(d,dtype=np.int64)
    for j,x in enumerate(odd):
        s=1
        for i in range(k):
            y=x[:i]+(-x[i],)+x[i+1:]
            H[even.index(y),j]=s
            s*=x[i]
    assert np.array_equal(H.T@H,k*I) and np.array_equal(H@H.T,k*I)
    for i in range(k):
        C=k*np.diag([x[i] for x in even])+H@np.diag([x[i] for x in odd])@H.T
        assert np.array_equal(C@C,4*k*(k-1)*I)
    H[0,np.flatnonzero(H[0])[0]]*=-1
    assert not np.array_equal(H@H.T,k*I)
    print('PASS k',k,'rank',d,'both bases, all squared biases, one-edge sign mutation rejected')
# Four rank-one projectors on (e1 +/- e2) and (e2 +/- e3), normalized.
# A diagonal majorant dominates each projector iff (1/a+1/b)/2 <= 1.
a,b=F(9,10),F(9,8)
assert (1/a+1/b)/2==1
assert 2*a+b==F(117,40)<3
print('PASS strict dual control',2*a+b,'< 3. This example lacks equality in the trace comparison.')
