"""Exact small examples for the simultaneous quadratic-decision classification."""
import itertools
import sympy as s
from sympy import Matrix
from collections import Counter

def coefficient_tables(root, effects):
    total = root * root
    masses = [(root * effect * root) for effect in effects]
    q = Matrix([[s.trace(state*elem) for elem in effects] for state in masses])
    prior = Matrix([s.trace(z) for z in masses])
    d = s.diag(*prior)
    k = d.inv()*q
    # Solve S L+L S=2R on matrix entries. S and our examples are real symmetric.
    inv = (s.kronecker_product(total, s.eye(total.rows))
           + s.kronecker_product(s.eye(total.rows), total)).inv()
    cols = [Matrix(inv*(2*z).reshape(root.rows**2, 1)).reshape(root.rows,root.rows)
            for z in masses]
    info = Matrix([[s.trace(z*L) for L in cols] for z in masses])
    defect = info - d*k*k
    assert q == q.T and k*s.ones(len(effects),1) == s.ones(len(effects),1)
    assert defect == defect.T and defect*s.ones(len(effects),1) == s.zeros(len(effects),1)
    assert defect.is_positive_semidefinite
    assert (q-info).is_positive_semidefinite
    return defect, k

def effects(n):
    return [s.diag(*[int(i==j) for j in range(n)]) for i in range(n)]

def plain(m):
    return coefficient_tables(m, effects(m.rows))[0]

def check():
    # Positive diagonal dominates all chosen off-diagonals, also for connected triples.
    tally=Counter()
    for a,b,c in itertools.product(range(3),repeat=3):
        for diag in ([7,7,7],[7,8,9]):
            t=Matrix([[diag[0],a,b],[a,diag[1],c],[b,c,diag[2]]])
            expected=(not any((a,b,c)) or (sum(bool(x) for x in (a,b,c))==1
                        and diag[0]==diag[1]==diag[2]))
            defect=plain(t)
            assert (defect == s.zeros(3)) == expected
            tally['pass' if expected else 'strict']+=1
    print('PASS exact positive triple families:',tally['pass'],'preserved and',tally['strict'],'strict')
    # Nontrivial ancilla; split one label into two duplicates.
    root=s.kronecker_product(Matrix([[3,1],[1,3]]), s.diag(1,2))
    p=s.diag(1,1,0,0)
    eff=[p/3, 2*p/3, s.eye(4)-p]
    d,k=coefficient_tables(root,eff)
    assert d==s.zeros(3) and k.row(0)==k.row(1)
    print('PASS common nonscalar ancillary state and unequal duplicate shares')
    # The failure on three nonorthogonal pure states is witnessed by an indicator.
    t=Matrix([[3,1,1],[1,3,1],[1,1,3]])
    defect=plain(t)/(t*t).trace()
    assert defect[0,0]>0
    print('PASS symmetric triple: excess scalar risk for first indicator',defect[0,0])
    # Directed losses on the quadratic-sufficient binary pair.
    t=Matrix([[2,1],[1,2]])
    r=[(t*p*t)/(t*t).trace() for p in effects(2)]
    delta=4*r[0]-r[1]; evals=delta.eigenvals()
    risk=(4*s.trace(r[0])+s.trace(r[1])-sum(abs(a)*k for a,k in evals.items()))/2
    assert s.simplify(risk-(25-s.sqrt(369))/20)==0
    pg=sum(min(r[1][i,i],4*r[0][i,i]) for i in range(2))
    assert pg==s.Rational(1,2) and risk<pg
    print('PASS binary asymmetric cost: postprocessed risk 1/2, optimal risk (25-sqrt(369))/20')
    # The state discrimination risks of source and target directions need not agree.
    assert plain(t)==s.zeros(2)
    print('PASS both estimation and discrimination statements are exact finite calculations')
if __name__=='__main__':
    check()
