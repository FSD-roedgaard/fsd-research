"""Characteristic-zero audit of all fair face coefficients, using integer pairs."""
from itertools import product
from pathlib import Path
import json,sys
import numpy as np
def check(path):
    z=json.loads(path.read_bytes());k=5;words=[w for j in range(k+1) for w in product(range(3),repeat=j) if all(i!=l for i,l in zip(w,w[1:]))]
    bits=list(product(range(2),repeat=3));ev=[v for v in bits if sum(v)%2==0]
    Id=np.eye(4,dtype=object);zero=Id*0;p=[]
    for b in bits:
        if b in ev:v=Id[:,ev.index(b)];p.append(3*np.outer(v,v))
        else:
            v=np.zeros(4,dtype=object)
            for i in range(3):
                nb=list(b);nb[i]^=1;v[ev.index(tuple(nb))]=(-1)**sum(b[:i])
            p.append(np.outer(v,v))
    m=[sum(((-1)**b[i]*v for b,v in zip(bits,p)),zero.copy()) for i in range(3)]
    assert all(np.array_equal(a@a,24*Id) for a in m)
    # O_i = sqrt(6) m_i/12. Scale every word by 12^5.
    tab=[]
    for w in words:
        a=Id
        for i in w:a=a@m[i]
        t=a*6**(len(w)//2)*12**(k-len(w))
        tab.append((zero,t) if len(w)%2 else (t,zero))
    for key,cut,maskset in [('B',Id-p[0]//3,bits[1:]),('C',p[0]//3,bits[:1])]:
        for col in z[key]:
            a=zero.copy();b=zero.copy()
            for j,c,d in col:
                f,h=tab[j];a+=c*f+6*d*h;b+=d*f+c*h
            assert not np.any(a@cut) and not np.any(b@cut)
            for mask in maskset:
                assert all(sum(row[h]*(-1)**sum(mask[i] for i in words[row[0]]) for row in col)==0 for h in (1,2))
    print('PASS Q(sqrt(6)): all 75 success and 89 slack face polynomials annihilate the prescribed signed-cube subspaces at fair weights.')
    print('PASS Q(sqrt(6)): all required deterministic sign evaluations vanish separately on every basis polynomial.')
if __name__=='__main__':
    check(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'frontier/three_bit_optimal.json')
