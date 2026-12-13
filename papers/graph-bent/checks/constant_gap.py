"""Check all coefficient functions by exact truth tables and ANF elimination.

For a fixed block choice, testing all prefixes of the coefficient list
requires just one incremental rank computation. Inner-product partners
stay symbolic in this test. The nonlinear coefficient functions and
proposed AND schedules are checked on all their inputs.
"""
from itertools import product
from functools import reduce
from operator import and_
import json

def degree_component(table, q, D):
    # Integer-encoded truth table / squarefree basis.
    N=1<<q
    full=(1<<N)-1
    coeff=table
    for i in range(q):
        shift=1<<i
        low=full//((1<<shift)+1)
        coeff^=(coeff&low)<<shift
    terms=set()
    while coeff:
        lo=coeff&-coeff
        coord=lo.bit_length()-1
        degree=coord.bit_count()
        assert degree<=D
        if degree==D:terms.add(coord)
        coeff^=lo
    return terms

def xor_rank_add(basis,row):
    r=row.copy()
    while r:
        p=max(r)
        if p in basis:r^=basis[p]
        else:
            basis[p]=r
            return
    raise AssertionError("dependent leading form")

def test(j,m):
    b=2*m+1
    q=j*b
    D=j*2*m
    full=(1<<(1<<q))-1
    columns=[full^(full//((1<<(1<<i))+1)) for i in range(q)]
    # The b coordinates of each block are z,t1,...,t(2m).
    factors=[]
    for a in range(j):
        start=a*b
        for k in range(1,b,2):
            factors.append((columns[start+k]&columns[start+k+1])^columns[start])
    G=reduce(and_,factors)
    assert 2*len(factors)-1==D-1
    # Independent check by scalar evaluations of G
    for x in range(1<<q):
        expected=1
        for a in range(j):
            y=x>>(a*b)
            z=y&1
            for _ in range(m):
                expected&=int(y&6==6)^z
                y>>=2
        assert (G>>x)&1==expected
    basis={}
    wires={}
    number=0
    choices=sorted(product(range(b),repeat=j),key=lambda t:(sum(bool(i) for i in t),t))
    for row in choices:
        active=[a for a,i in enumerate(row) if i]
        if not active:val=G
        else:
            a=active[0]
            parent=row[:a]+(0,)+row[a+1:]
            val=wires[parent]&columns[a*b+row[a]]
        wires[row]=val
        expected_value=G
        expect={0}
        for a,i in enumerate(row):
            # top form is all t, optionally all variables less the paired t
            power=(1<<b)-2
            local={power}
            if i:
                mate=i+1 if i%2 else i-1
                local.add((power+1)^(1<<mate))
                expected_value&=columns[a*b+i]
            expect={x|(y<<(a*b)) for x in expect for y in local}
        assert val==expected_value
        component=degree_component(val,q,D)
        assert component==expect
        xor_rank_add(basis,component)
        number+=1
        assert len(basis)==number
        N=q+number
        assert (D-1)+(number-1)+N==2*N-j-2
    assert number==b**j
    return dict(j=j,m=m,q=q,D=D,degree_bent=D+1,max_s=number,
                exact_tables=number,rows_each=1<<q,
                degree_D_rank=len(basis),max_N=N,max_N_ANDs=2*N-j-2)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Keep assertions enabled")
    tests=[(1,1),(1,2),(1,3),(1,6),(2,1),(2,2),(3,1),(3,2),(4,1)]
    examples=[test(*params) for params in tests]
    print(json.dumps({'examples':examples,
        'prefixes':sum(e['exact_tables'] for e in examples),
        'coefficient_bits':sum(e['exact_tables']*e['rows_each'] for e in examples)},
        indent=2,sort_keys=True))
