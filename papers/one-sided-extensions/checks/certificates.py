"""Print and verify the sharp example via rational sector programs."""
from fractions import Fraction as F
from partitions import partitions, sector
if not __debug__: raise RuntimeError("Enable assertions")
for d,k in [(4,3),(5,3)]:
    opt={}
    for v in partitions(k,d):
        opt[v]=sector(v)[0]
        print("d =",d,"partition",v,"distance",opt[v])
    if d==4:
        assert opt == {(3,0,0,0):F(1,2),(2,1,0,0):F(8,15),(1,1,1,0):F(1,2)}
        v=[(F(3,10),F(1,6)),(F(1,5),0),(0,F(1,3)),(0,0)]
        assert max(map(sum,v))==F(7,15) and all(q<=F(1,2) for q in v[0])
        assert max(opt.values())==1-sum(v[0])==F(8,15)
    else:
        assert opt[(1,1,1,0,0)]==max(opt.values())==F(2,3)
print("PASS exact hook distance and non-necessity of divisibility")
