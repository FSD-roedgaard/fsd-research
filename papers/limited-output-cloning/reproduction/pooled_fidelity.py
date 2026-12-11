"""Synthetic algebra and finite-type controls for the pooled fidelity theorem. Python 3.9+ and NumPy."""
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, floor, log2
import numpy as np


def state(paydim):
    # Sum of all six permutation matrices, with partial transpose on R.
    d=paydim
    labels=list(product(range(d),repeat=3))
    at={x:i for i,x in enumerate(labels)}
    h=np.zeros((d**3,d**3),dtype=int)
    for i,src in enumerate(labels):
        for perm in permutations(range(3)):
            dst=tuple(src[k] for k in perm)
            h[at[(src[0],dst[1],dst[2])],at[(dst[0],src[1],src[2])]]+=1
    w=np.zeros((d**3,d),dtype=int)
    swap=np.zeros_like(h)
    for i,(r,a,b) in enumerate(labels):
        if r==a: w[i,b]+=1
        if r==b: w[i,a]+=1
        swap[i,at[(r,b,a)]]=1
    assert np.array_equal(h,np.eye(d**3,dtype=int)+swap+w@w.T)
    assert np.array_equal(w.T@w,2*(d+1)*np.eye(d,dtype=int))
    # Test the virtual depolarizing channel on a complete matrix-unit basis.
    for j,l in product(range(d),repeat=2):
        left=w[:,j].reshape(d**2,d).T@w[:,l].reshape(d**2,d)
        right=np.zeros((d,d),dtype=int)
        right[j,l]=d+2
        if j==l: right+=np.eye(d,dtype=int)
        assert np.array_equal(left,right)
    eig=np.linalg.eigvalsh(h)
    assert np.isclose(eig[-1],2*(d+2))
    assert np.isclose(eig[-d],2*(d+2))
    assert np.isclose(eig[-d-1],2)
    return w


def finite_type(d,n):
    denom=2*(d+1)
    q=F(d-1,denom)
    m=floor(n*q)
    dim=comb(n,m)*(d-1)**m
    mass=F(comb(n,m)*(d-1)**m*(d+3)**(n-m),denom**n)
    h=-float(1-q)*log2(float(1-q))-float(q)*log2(1/denom)
    assert dim.bit_length() <= n*h+1 # weak finite check; proof uses Stirling.
    return h,log2(dim)/n, float(mass)


def validate_tensor_truncation(d,w):
    # Use two physical note pairs and truncate a pure top vector on its B strings.
    n=2
    top=(w[:,0]/np.sqrt(2*(d+1))).reshape(d*d,d)
    mat=np.kron(top,top)
    density=np.einsum("ij,ik->jk", mat.conj(), mat, optimize=False)
    assert np.isfinite(density).all()
    assert np.allclose(density,np.diag(np.diag(density)))
    p=np.array([(d+3)/(2*(d+1))]+[1/(2*(d+1))]*(d-1))
    assert np.allclose(np.diag(density),np.kron(p,p))
    for k in range(1,d**2+1):
        ids=np.argsort(np.diag(density))[-k:]
        projected=np.zeros_like(mat)
        projected[:,ids]=mat[:,ids]
        norm=np.linalg.norm(projected)
        assert np.linalg.matrix_rank(projected)==k
        assert abs(np.vdot(mat,projected/norm))**2>=norm**2-2e-14


if __name__=='__main__':
    for d in range(2,7):
        w=state(d)
        validate_tensor_truncation(d,w)
    print("PASS: all permutation-moment and Gram identities and virtual matrix units, dimensions 2..6.")
    print("PASS: top multiplicity d and relative subleading spectral radius 1/(d+2), dimensions 2..6.")
    print("PASS: two-note Schmidt type and retained-overlap identities, all ranks, dimensions 2..6.")
    for n in (10,100,1000):
        h,r,s=finite_type(4,n)
        print(f"d=4 n={n}: critical rate {h:.9f}, one type rate {r:.9f}, retained top mass {s:.9f}")
