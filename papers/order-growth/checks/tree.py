"""Finite exact cylinder checks for growing a tree along independent rays.

Levels 1 to R have k_r dyadic cells, indexed from 0 at the left.
The process continues forever. All cells of levels <=R are eventually
hit a.s. because each terminal ray class has constant positive probability.
For a cylinder of length m<=R, the first m visits are all visible: no path
of length R can have filled before visit R. The first m terminal ray indices
therefore give the *actual* observed vertices, without stopping the clock.

Test the original tree and laws conditioned on extra, compatible precedence
relations among vertices of the first R levels. On the latter event the
order being observed is the transitive closure after adding the relations.
Histories violating any condition contribute zero. The continuation from
an admissible prefix depends only on its visited ideal.

Only exact integer and Fraction calculations are used. This script does
not certify an infinite limiting law or the probability of infinitely many
conditions. Run with CPython 3.12 and its standard library.
"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, prod

R = 5


def k(r):
    return 1 << (r.bit_length()-1)


K = k(R)
nodes = [(r,j) for r in range(1,R+1) for j in range(k(r))]
N = len(nodes)
FULL = (1<<N)-1
paths = [[nodes.index((r,t*k(r)//K)) for r in range(1,R+1)]
         for t in range(K)]
parent = [0 if r==1 else 1<<nodes.index((r-1,j*k(r-1)//k(r)))
          for r,j in nodes]
weight = [F(1,k(r)) for r,j in nodes]


def verts(mask):
    return [i for i in range(N) if mask>>i&1]


def observe(mask,t):
    # A skipped ray here means an actual vertex strictly below the cutoff
    # of our computation, not a physical pause in the infinite process.
    return next((v for v in paths[t] if not mask>>v&1),None)


def prefix(ray_indices):
    mask = 0
    word = []
    for t in ray_indices:
        v = observe(mask,t)
        assert v is not None
        word.append(v)
        mask |= 1<<v
    return tuple(word)


prefixes = [Counter(prefix(w) for w in product(range(K),repeat=m))
            for m in range(R+1)]


def check(extra):
    print('extra precedences',extra)
    # Compute transitive strict predecessor sets in level order.
    anc = parent.copy()
    for a,b in extra:
        assert a[0]<b[0]
        anc[nodes.index(b)] |= 1<<nodes.index(a)
    for v in range(N):
        for u in verts(anc[v]):
            anc[v] |= anc[u]
    def fits(mask,v):
        return (anc[v] & ~mask)==0

    ideals = [mask for mask in range(FULL+1)
              if all(fits(mask,v) for v in verts(mask))]
    ideals.sort(key=int.bit_count)
    # fwd[I] is the probability of visiting I as the first |I| distinct
    # visible vertices while respecting all added conditions up to then.
    # When all R ancestors on a ray are present, the next event on that
    # ray affects no remaining test. Summing its geometric waiting tail
    # renormalizes by non-skipped mass. An illegal next vertex, however,
    # is a genuine failure and stays in this denominator.
    fwd = Counter({0:F(1)})
    extrema = {0:(F(1),F(1))}
    skipped_states = 0
    for mask in ideals[:-1]:
        hits = Counter(observe(mask,t) for t in range(K))
        skip = hits.pop(None,0)
        skipped_states += int(skip>0)
        assert skip<K
        enabled = [v for v in verts(FULL^mask) if not parent[v]&~mask]
        assert set(hits)==set(enabled)
        for v,count in hits.items():
            assert F(count,K)==weight[v]
            if not fits(mask,v):
                continue
            new = mask|(1<<v)
            step = F(count,K-skip)
            fwd[new] += fwd[mask]*step
            lo,hi = extrema[mask]
            a,b = extrema.get(new,(1,0))
            extrema[new] = (min(a,lo*step),max(b,hi*step))
    assert set(fwd)==set(ideals) and skipped_states>0

    # h[I] is the probability of satisfying all future precedence tests.
    # This independent backward calculation uses 1/k_r directly, solving
    # h(I)=P(skip)*h(I)+sum_{legal v} h(I+v)/k_level(v).
    h = {FULL:F(1)}
    for mask in reversed(ideals[:-1]):
        enabled = [v for v in verts(FULL^mask) if not parent[v]&~mask]
        mass = sum(weight[v] for v in enabled)
        h[mask] = sum(weight[v]*h[mask|(1<<v)] for v in enabled
                      if fits(mask,v))/mass
        assert 0<h[mask]<=1
    assert h[0]==fwd[FULL]
    if len(extra)==0:
        assert h[0]==1
    if len(extra)==1:
        assert h[0]==F(3,4)
    for j in range(N+1):
        assert sum(fwd[I]*h[I] for I in ideals if I.bit_count()==j)==h[0]
    print('  P(success)=%s, ideals=%d, nonterminal ideals with skips=%d'
          % (h[0],len(ideals),skipped_states))

    @lru_cache(None)
    def extensions(mask):
        # Independent count from above by deleting a maximal vertex.
        if not mask:
            return 1
        active = verts(mask)
        return sum(extensions(mask^(1<<v)) for v in active
                   if not any(anc[u]>>v&1 for u in active))

    # The compressed histories that remove skipped rays need NOT have
    # equal probabilities for a common final set. Check this warning.
    assert extrema[FULL][0] < extrema[FULL][1]
    print('  compressed completions=%d, conditioned min=%s, max=%s'
          % (extensions(FULL),*(v/h[0] for v in extrema[FULL])))

    for m,records in enumerate(prefixes):
        count = Counter()
        seen = {}
        for word,ways in records.items():
            mask = 0
            path_prob = F(1)
            for v in word:
                if not fits(mask,v):
                    break
                new = mask|(1<<v)
                # Conditional chance of each unskipped edge from a
                # true cylinder, using future success probabilities.
                path_prob *= weight[v]*h[new]/h[mask]
                mask = new
            else:
                direct = F(ways,K**m)*h[mask]/h[0]
                formula = prod((weight[v] for v in verts(mask)),start=F(1))
                formula *= h[mask]/h[0]
                assert direct==path_prob==formula
                assert seen.setdefault(mask,direct)==direct
                count[mask] += 1
        assert set(count)=={I for I in ideals if I.bit_count()==m}
        assert sum(count[I]*seen[I] for I in count)==1
        pairs = F(0)
        deficiency = Counter()
        for I in count:
            assert count[I]==extensions(I)
            prob = count[I]*seen[I]
            assert prob==fwd[I]*h[I]/h[0]
            degrees = [anc[v].bit_count() for v in verts(I)]
            pairs += prob*sum(degrees)
            if m:
                deficiency[m-1-max(degrees)] += prob
        if m>=2:
            assert sum(deficiency.values())==1
            print('  m=%d, ideals=%d, histories=%d, max e(I)=%d, pair=%s, B=%s'
                  % (m,len(count),sum(count.values()),max(count.values()),
                     pairs/comb(m,2),','.join('%d:%s'%(b,deficiency[b])
                                              for b in sorted(deficiency))))


if __name__ == '__main__':
    print('R=%d, levels=%s. Each (r,j) indexes the j-th dyadic cell from 0.' %
          (R,[k(i) for i in range(1,R+1)]))
    print('pair = comparable probability for a random distinct pair.')
    print('B = deficit m - largest inclusive past size, shown as value:probability.')
    first = ((2,0),(3,1))
    check([])
    check([first])
    check([first,((3,1),(4,0)),((4,3),(5,1)),((4,2),(5,0))])
    print('PASS equal cylinder probabilities through m=5 in all three laws.')
    print('PASS forward and backward checks with skip correction for eventual success.')
    print('Skipped-ray compression is only for continuation, not an order-invariant law.')
