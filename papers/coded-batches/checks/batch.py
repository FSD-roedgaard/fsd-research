"""Causal public plans for batched parity queries. Python 3.10+, standard library."""
from functools import lru_cache, reduce
from itertools import combinations
from operator import xor
from fractions import Fraction

M = 7
UNITS = tuple(1 << i for i in range(M))
HAM = (7, 25, 42, 75)
COORD = UNITS[:4]
MODERATE = tuple(q for q in range(1 << M) if q.bit_count() in (3, 4))


@lru_cache(maxsize=8192)
def lookup(basis):
    table = {0: 0}
    for i, v in enumerate(basis):
        table.update({q ^ v: s | 1 << i for q, s in table.items()})
    assert len(table) == 1 << len(basis)
    return table


@lru_cache(maxsize=2048)
def representatives(basis):
    free = lookup(basis)
    table = {q ^ e: e for q in free for e in (0,) + UNITS}
    assert len(table) == 128
    return table


def swap(x, a, b):
    return x ^ a ^ b if bool(x & a) != bool(x & b) else x


@lru_cache(maxsize=8192)
def align_anchor(basis, anchor):
    e = representatives(basis)[anchor]
    if not e:
        return basis
    old = lookup(basis)
    options = []
    for a, b in combinations(UNITS, 2):
        if (e ^ a ^ b) in old and bool(anchor & a) != bool(anchor & b):
            nxt = tuple(swap(w, a, b) for w in basis)
            assert anchor in lookup(nxt)
            options.append((sum(w != v for w, v in zip(basis,nxt)),nxt))
    return min(options)[1]


def step(bank, rows, policy, writable=True):
    """Fresh coordinates, output mask selectors, write selectors, resulting bank."""
    assert rows
    anchor = rows[-1]
    if policy == "hamming":
        repair = representatives(bank)
        fresh = []
        pool = bank
        # The anchor's one-product correction, if nonzero, is part of a projected basis.
        order = (anchor,) + tuple(rows[:-1])
        for q in order:
            if q not in lookup(pool):
                e = repair[q]
                assert e and e not in lookup(pool)
                fresh.append(e)
                pool += (e,)
        nxt = align_anchor(bank,anchor) if writable else bank
    elif policy == "coordinate":
        touched = reduce(int.__or__, rows, 0)
        fresh = [e for e in UNITS if touched & e and e not in bank]
        pool = bank + tuple(fresh)
        if writable:
            incoming = [e for e in UNITS if anchor & e and e not in bank]
            evict = [i for i,e in enumerate(bank) if not anchor & e][:len(incoming)]
            replacement = dict(zip(evict,incoming))
            nxt = tuple(replacement.get(i,e) for i,e in enumerate(bank))
        else:
            nxt = bank
    else:
        raise ValueError(policy)
    table = lookup(pool)
    return (tuple(e.bit_length()-1 for e in fresh),
            tuple(table[q] for q in rows), tuple(table[w] for w in nxt), nxt)


def plan(policy, requests, batch_size, writable=True):
    assert batch_size > 0 and requests and all(q in MODERATE for q in requests)
    initial = HAM if policy == "hamming" else COORD
    bank = initial
    steps = []
    for start in range(0,len(requests),batch_size):
        group = requests[start:start+batch_size]
        # No end-of-stream free carry is needed. Do not charge redundant final writes.
        fresh, out, update, bank = step(bank,group,policy,
                                         writable and start + len(group) < len(requests))
        steps.append((fresh,out,update))
    return initial,steps


def rank_distribution(k):
    p = [Fraction(1),Fraction(0),Fraction(0),Fraction(0)]
    for _ in range(k):
        after = [Fraction(0)] * 4
        for i,h in enumerate(map(Fraction,["1/5","11/35","19/35","1"])):
            after[i] += p[i]*h
            if i<3:
                after[i+1] += p[i]*(1-h)
        p=after
    return p


@lru_cache(maxsize=None)
def tariff(k):
    p=rank_distribution(k)
    return (sum(j*v for j,v in enumerate(p)),3*(1-Fraction(1,2)**k),
            1-p[0],1-Fraction(1,14)**k)


def expected_cost(total, window, repeat):
    from math import comb
    result=[Fraction(0)]*4
    for i in range(0,total,window):
        size=min(window,total-i)
        required=int(i==0)
        trials=size-required
        for j in range(trials+1):
            prob=comb(trials,j)*(1-repeat)**j*repeat**(trials-j)
            for k,v in enumerate(tariff(required+j)):
                result[k] += prob*v
    return result
