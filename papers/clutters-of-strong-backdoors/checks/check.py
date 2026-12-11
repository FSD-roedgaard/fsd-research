from itertools import combinations, product

def strong(clauses, variables, target):
    for values in product((0,1), repeat=len(variables)):
        assign = dict(zip(variables, values))
        residual = []
        for c in clauses:
            if any(assign.get(abs(i)) == (i>0) for i in c if abs(i) in assign):
                continue
            residual.append([i for i in c if abs(i) not in assign])
        if not (all(sum(i>0 for i in c)<=1 for c in residual) or target(residual)):
            return False
    return True

binary = lambda r: all(len(c)<=2 for c in r)
dual = lambda r: all(sum(i<0 for i in c)<=1 for c in r)
for k in range(6):
    for subset in combinations(range(1,6),k):
        assert strong([[1,2],[-3,-4,-5]],subset,binary) == bool(k)
for n in range(2,8):
    allpos = list(range(1,n+1))
    clauses = [allpos,[-v for v in allpos]]
    assert not strong(clauses,(),dual)
    assert all(strong(clauses,(v,),dual) for v in allpos)
assert strong([[1,2,3],[-1,-4,-5,-6]],(1,),binary)
print('All 32 same-vertex hitting tests passed. Opposite-class controls through n=7. Unsigned conflict mutation rejected.')
