"""Independent finite subspace, score, syndrome and re-encoding controls."""
from fractions import Fraction
from itertools import combinations,product
from math import comb
import json
from batch import MODERATE,COORD,HAM,UNITS,plan,step,lookup,tariff,rank_distribution

def spaces(n,k):
    for piv in combinations(range(n),k):
        free=[(i,j) for i,p in enumerate(piv) for j in range(p+1,n) if j not in piv]
        for v in range(1<<len(free)):
            rows=[1<<p for p in piv]
            for b,(i,j) in enumerate(free):
                if v>>b & 1: rows[i] |= 1<<j
            yield tuple(rows)

def words(basis):
    span={0}
    for b in basis:
        span |= {x^b for x in span}
    return span

def evaluate(wires,selection):
    out=0
    for i,q in enumerate(wires):
        if selection>>i & 1:
            out ^= q
    return out

def controls():
    S=set(MODERATE)
    histogram={}
    ham=[]
    for k in range(4,8):
        count=best=ties=0
        for basis in spaces(7,k):
            U=words(basis)
            score=len(U&S)
            count+=1
            if k==4 and min(q.bit_count() for q in U if q)>=3:
                ham.append(basis)
            if score>best:best,ties=score,1
            elif score==best:ties+=1
        histogram[str(k)]=[count,best,ties]
    assert len(ham)==30 and [v[1] for v in histogram.values()]==[14,22,38,70]
    walsh=[sum((-1)**((q&c).bit_count()%2) for q in S) for c in range(128)]
    for c,num in enumerate(walsh):
        assert num==[70,0,-10,0,6,0,-10,0][c.bit_count()]
    # Every elected anchor's syndrome correction is in a smallest joint basis.
    pairs=0
    for basis in ham:
        U=words(basis)
        for a,b in product(MODERATE,repeat=2):
            fresh,outputs,updates,new=step(basis,[a,b],"hamming")
            expected_dim= (a not in U) + (b not in U and (b^a) not in U)
            pool=basis+tuple(1<<i for i in fresh)
            assert len(fresh)==expected_dim
            assert [evaluate(pool,v) for v in outputs]==[a,b]
            assert tuple(evaluate(pool,v) for v in updates)==new
            H=words(new)
            assert b in H and len(H)==16 and min(q.bit_count() for q in H if q)>=3
            pairs+=1
    # Make independent i.i.d. raw pair counts for fixed C03 construction.
    U=words(HAM);c=words(COORD)
    costs=[(int(a not in U)+int(b not in U and (a^b) not in U),
            ((a|b)&112).bit_count()) for a,b in product(MODERATE,repeat=2)]
    means=[Fraction(sum(x[j] for x in costs),len(costs)) for j in (0,1)]
    assert tuple(means)==tariff(2)[:2]
    # Universality on a larger projective Hamming length, constructed mask law:
    # uniform word in a randomly coordinate-permuted Hamming code.
    # Coordinate symmetrization character spectrum is simplex-weight only.
    large=[]
    for h in [2,3,4,5]:
        n=2**h-1; weight=2**(h-1)
        large.append([n,n-h,str(Fraction(2**h-1,comb(n,weight)))])
    # GF(3)^4 with four distinct projective-check columns. Enumerate the mask
    # law from the 24 permuted codes with weights normalized by 216.
    from itertools import permutations
    points=list(product(range(3),repeat=4))
    columns=((1,0),(0,1),(1,1),(1,2))
    def syndrome(cols,x):
        return tuple(sum(a*v[j] for a,v in zip(x,cols))%3 for j in (0,1))
    from collections import Counter
    counts=Counter(x for m in permutations(columns) for x in points if syndrome(m,x)==(0,0))
    # Permutations alone do not symmetrise nonzero coefficient signs in GF(3).
    # Also use independent unit scalings (monomial code orbit).
    sym=Counter()
    for x,n in counts.items():
        for d in product([1,2],repeat=4):
            sym[tuple(a*b%3 for a,b in zip(x,d))]+=n
    total=sum(sym.values());assert total==3456
    def dot(x,y):return sum(i*j for i,j in zip(x,y))%3
    score={}
    for z in points:
        if not any(z):continue
        # Real part of character at nonzero residues in GF(3) is -1/2.
        score[z]=Fraction(sum(n*(2 if dot(x,z)==0 else -1) for x,n in sym.items()),2*total)
    L=max(score.values())
    assert L==Fraction(1,4)
    for u in product(range(3),repeat=2):
        if any(u):assert score[tuple(dot(v,u) for v in columns)]==L
    # Enumerate all independent pairs of dual rows, no quotient classification assumptions.
    best=Fraction(0);ct=0
    for i,a in enumerate(points[1:],1):
        for b in points[i+1:]:
            if all((x+y)%3==0 for x,y in zip(a,b)):continue
            ct+=1
            p=Fraction(sum(n for x,n in sym.items() if dot(a,x)==dot(b,x)==0),total)
            best=max(p,best)
    assert best==(1+8*L)/9
    return dict(binary_four_to_seven_spaces=histogram,hamming_labeled_banks=len(ham),
                symbolic_batch_and_anchor_cases=pairs,pair_mean=[str(v) for v in means],
                simplex_orbit_examples=large,ternary_dual_pairs=ct,
                ternary_lambda=str(L),ternary_best_two_checks=str(best),
                coded_coordinate_means={str(k):[str(v) for v in tariff(k)[:2]] for k in (0,1,2,3,4,8,16)})

if __name__=="__main__":
    print(json.dumps(controls(),indent=2))
