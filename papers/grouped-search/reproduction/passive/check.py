"""Exact finite checks for M1 and M2; the all-parameter result is a written proof."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json


def multinomial_cells(sizes, p, delta, j, event_only):
    total = sum(sizes)
    yes = [p * h / total + (delta / total if i == j else 0) for i, h in enumerate(sizes)]
    no = [(1 - p) * h / total - (delta / total if i == j else 0) for i, h in enumerate(sizes)]
    return yes + ([sum(no)] if event_only else no)


def gram(null, left, right):
    return sum(x * y / q for q, x, y in zip(null, left, right))


def partitions(total, length, cap):
    if length == 0:
        if total == 0:
            yield ()
        return
    for head in range(min(cap, total - length + 1), (total - 1) // length, -1):
        for tail in partitions(total - head, length - 1, head):
            yield (head,) + tail


def objective(h):
    # exp(H) at alpha=1/4 gives an exact integer.
    return max((4 * (j + 2)) ** count for j, count in enumerate(h))


def capacity(M, K):
    weights = [4 * (j + 2) for j in range(K)]
    powers = [[w**i for i in range(1, M-K+2)] for w in weights]
    thresholds = sorted(set(x for row in powers for x in row))
    for t in thresholds:
        cap = [sum(v <= t for v in row) for row in powers]
        if min(cap) and sum(cap) >= M:
            return t
    raise AssertionError("No configuration")


def main():
    cases = 0
    for M in range(1, 9):
        for K in range(1, M + 1):
            for h in partitions(M, K, M):
                for p, delta in [(F(1,4),F(1,8)), (F(1,2),F(1,2)), (F(1,128),F(1,256))]:
                    q = [p*x/M for x in h]
                    a = delta/M
                    for event_only in (False, True):
                        null = multinomial_cells(h,p,delta,None,event_only)
                        alternatives = [multinomial_cells(h,p,delta,i,event_only) for i in range(K)]
                        for i, left in enumerate(alternatives):
                            for j, right in enumerate(alternatives):
                                if event_only:
                                    expected = 1 + a*a/(1-p) + (a*a/q[j] if i==j else 0)
                                else:
                                    expected = 1 + (a*a/(q[j]*(1-p)) if i==j else 0)
                                assert gram(null,left,right) == expected
                                cases += 1
    # Independently enumerate all ordered records of three launches.
    h = (3,2,1)
    pathchecks = 0
    for event_only in (False,True):
        null = multinomial_cells(h,F(1,4),F(1,8),None,event_only)
        alts = [multinomial_cells(h,F(1,4),F(1,8),i,event_only) for i in range(3)]
        n=3
        chi = F()
        for path in product(range(len(null)),repeat=n):
            probs=[row[path[0]]*row[path[1]]*row[path[2]] for row in [null]+alts]
            chi += (sum(probs[1:])/3-probs[0])**2/probs[0]
            pathchecks+=1
        assert chi==sum(gram(null,x,y)**n for x in alts for y in alts)/9-1
    designs = 0
    for M in range(1,23):
        for K in range(1,M+1):
            optimum=min(map(objective,partitions(M,K,M)))
            assert optimum==capacity(M,K)
            designs+=1
    M,K=30,4
    all_designs=list(partitions(M,K,M))
    best=min(all_designs,key=objective)
    balanced=(8,8,7,7)
    assert objective(best)<objective(balanced)
    result=dict(gram_equalities=cases,ordered_three_trial_records=pathchecks,exhaustive_design_instances=designs,
                example=dict(M=M,K=K,alpha="1/4",optimal_rate_factor_bins=best,e_to_H=objective(best),balanced_bins=balanced,balanced_e_to_H=objective(balanced)))
    print(json.dumps(result,indent=2))

if __name__ == "__main__":
    main()
