"""Verify the period equality classification and the rank-spectrum contact expressions."""
import itertools
import json
import math
from fractions import Fraction as Q

def boolean_forms(n):
    full=(1<<(1<<n))-1
    linear=[sum(((a&x).bit_count()%2)<<x for x in range(1<<n)) for a in range(1<<n)]
    return [v^c for c in (0,full) for v in linear]

def degree(f,n):
    a=[(f>>x)&1 for x in range(1<<n)]
    for j in range(n):
        for x in range(1<<n):
            if x>>j&1:a[x]^=a[x^(1<<j)]
    return max((x.bit_count() for x in range(1<<n) if a[x]),default=0)

def scalar3():
    af=boolean_forms(3)
    allf=set(range(256))
    sets=[set(af)]
    gates={a&b for a,b in itertools.combinations_with_replacement(af,2)}
    sets.append({f^g for f in af for g in gates})
    twice=set()
    for g in gates:
        ops=set(af)|{f^g for f in af}
        twice.update(v^(a&b) for a,b in itertools.combinations_with_replacement(ops,2) for v in ops)
    sets.append(twice)
    assert sets[-1]==allf
    tight=0
    for f in allf:
        k=next(i for i,S in enumerate(sets) if f in S)
        counts=[sum(((f>>x)^(f>>(x^h)))&1 for x in range(8)) for h in range(8)]
        actual=1+Q(1,4**k)
        period=2*sum(max(v,8-v) for v in counts)*Q(1,64)
        assert actual<=period and ((actual==period)==(degree(f,3)<=2))
        tight+=actual==period
    return {'functions':len(allf),'equality':tight,'strict':256-tight}

def polar(n,mask):
    pairs=list(itertools.combinations(range(n),2))
    rows=[0]*n
    for bit,(i,j) in enumerate(pairs):
        if mask>>bit&1:rows[i]^=1<<j;rows[j]^=1<<i
    return rows

def rank(rows):
    pivot={}
    for row in rows:
        while row:
            j=row.bit_length()-1
            if j not in pivot:pivot[j]=row;break
            row^=pivot[j]
    return len(pivot)

def symbol(rows,h):
    return sum(((v&h).bit_count()%2)<<j for j,v in enumerate(rows))

def pencil(n,A,B):
    X,Y=polar(n,A),polar(n,B)
    weights=[0,rank(X)//2,rank(Y)//2,rank([x^y for x,y in zip(X,Y)])//2]
    Z=sum(Q(1,4**w) for w in weights)
    normalized=Q(4,2**n)*sum(Q(1,2**rank([symbol(X,h),symbol(Y,h)])) for h in range(2**n))
    assert Z==normalized
    return Z,sum(Q(w,4**w) for w in weights)/Z

def main():
    four=[pencil(4,A,B) for A in range(64) for B in range(A,64)]
    five=[pencil(5,(j*541+13)%1024,(j*47+51)%1024) for j in range(320)]
    pairs=list(itertools.combinations(range(5),2));a=1<<pairs.index((0,1));b=(1<<pairs.index((1,2)))+(1<<pairs.index((3,4)))
    Z,p=pencil(5,a,b)
    assert (Z,p)==(Q(11,8),Q(4,11))
    print(json.dumps({'scalar_n3':scalar3(),'four_variable_unordered_pencils':len(four),'five_variable_deterministic_pencils':len(five),'example':[str(Z),str(p)],'one_fifth_value':round(3-math.log2(5)-2/5,12)},indent=2))
if __name__=='__main__':main()
