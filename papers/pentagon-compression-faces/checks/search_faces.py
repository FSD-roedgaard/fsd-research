"""Complete finite enumeration. Python 3.8+, standard library only."""
from itertools import combinations
import json
def realizable(word):
    return any(tuple((word >> ((i+j)%5))&1 for j in range(4))==(1,0,0,1) for i in range(5))
concepts=[w for w in range(32) if realizable(w)]
faces=[31 ^ (1<<i) for i in range(5)]
messages=[(0,None)]+[(1<<i,y) for i in range(5) for y in (0,1)]

def solve(chosen):
    # Each selected face has 9 realized traces and exactly 9 incident messages.
    # Bijection forces every incident message to decode to a valid trace with its
    # own label and forces distinct restrictions for each pair in the same face.
    active=[[f for f in chosen if (f&m)==m] for m,y in messages]
    options={i:[w for w in range(32) if (y is None or int(bool(w&m))==y) and
            all(any(c&f==w&f for c in concepts) for f in active[i])]
             for i,(m,y) in enumerate(messages) if active[i]}
    shared={(i,j):set(active[i])&set(active[j]) for i in options for j in options}
    visited=0
    def search(unassigned,partial):
        nonlocal visited
        visited+=1
        if not unassigned: return partial
        i=min(unassigned,key=lambda j:len(unassigned[j]))
        for w in unassigned[i]:
            remaining={j:[u for u in allowed if all(u&f!=w&f for f in shared[i,j])]
                    for j,allowed in unassigned.items() if j!=i}
            if all(remaining.values()):
                ans=search(remaining,dict(partial,**{str(i):w}))
                if ans is not None:return ans
        return None
    witness=search(options,{})
    if witness is not None:
        for f in chosen:
            for t in {c&f for c in concepts}:
                assert any(m&f==m and (y is None or int(bool(t&m))==y)
                           and witness[str(i)]&f==t for i,(m,y) in enumerate(messages))
    return {'faces':chosen,'witness':witness,'nodes':visited}

if __name__=='__main__':
    results=[solve(fs) for s in range(1,6) for fs in combinations(faces,s)]
    assert all((r['witness'] is not None)==(len(r['faces'])<=3) for r in results)
    print(json.dumps(results,indent=2))
