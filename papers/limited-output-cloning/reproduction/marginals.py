"""Exact small Gram checks and a numerical check of the achieving quantum instrument.

Requires NumPy; the independent coordinate-count checks use exact integers.
This script only evaluates mathematical matrices and fabricated reference states.
"""
from itertools import product
from math import sqrt, isclose
from fractions import Fraction as F
import numpy as np


def support(d, k, a, b):
    return (a + b*k/d + sqrt((a - b*k/d)**2 + 4*a*b/d**2))/2


def projector_columns(d, k):
    rows = list(product(range(d), range(d), range(k)))
    p = np.zeros((len(rows), k), dtype=int)
    q = np.zeros((len(rows), d), dtype=int)
    for i, (r, live, back) in enumerate(rows):
        if r == live:
            p[i, back] = 1
        if r == back:
            q[i, live] = 1
    assert np.array_equal(p.T @ p, d*np.eye(k, dtype=int))
    assert np.array_equal(q.T @ q, k*np.eye(d, dtype=int))
    assert np.array_equal(p.T @ q, np.eye(k, d, dtype=int))
    return p, q


def reference_marginal(psi):
    return np.einsum("rab,sab->rs", psi, psi.conj())


def fidelity_pair(psi):
    d = psi.shape[0]
    f = (abs(np.einsum("rrb->b", psi))**2).sum() / d
    g = (abs(np.einsum("rar->a", psi))**2).sum() / d
    return float(f), float(g)


def check_witness(d, k, a, b, p, q):
    # In the maximal plane choose the positive linear combination of p_0,q_0.
    lam = support(d, k, a, b)
    coeffs = (a, d*(lam-a))
    vec = coeffs[0]*p[:, 0] + coeffs[1]*q[:, 0]
    vec = vec/np.linalg.norm(vec)
    psi = np.zeros((d,d,d),dtype=float)
    psi[:,:,:k] = vec.reshape(d,d,k)
    avg = np.zeros((d,d))
    f0,g0 = 0.,0.
    for j in range(d):
        # X is real, and X on R equals its own componentwise conjugate.
        branch = np.roll(psi, j, axis=(0,1,2))
        avg += reference_marginal(branch)/d
        f,g = fidelity_pair(branch)
        f0 += f/d
        g0 += g/d
    assert np.allclose(avg, np.eye(d)/d, atol=3e-13)
    assert isclose(a*f0 + b*g0, lam, abs_tol=1e-12)
    # Direct optimization on the entire compressed Hilbert space, including
    # orthogonal planes outside the explicit achieving witness.
    dense = (a*(p @ p.T) + b*(q @ q.T))/d
    assert isclose(np.linalg.eigvalsh(dense)[-1], lam, abs_tol=1e-12)


def joint_pass(d,k):
    return (d+k+5 + sqrt((d+k+5)**2 - 8*(d+2)))/(2*(d+1)*(d+2))


def check_pooled_counterexample():
    # Lower bound sqrt(52)>7.21 and upper bound sqrt(73)<8.55, by exact squaring.
    assert F(721,100)**2 < 52
    assert F(855,100)**2 > 73
    assert (10+F(721,100))/150 > ((11+F(855,100))/60)**2
    isolated=joint_pass(4,2)**2
    pooled=joint_pass(4,1)*joint_pass(4,4)
    assert pooled > isolated
    return isolated, pooled


if __name__=='__main__':
    count=0
    for d in range(2,8):
        for k in range(1, d+1):
            p, q = projector_columns(d,k)
            for a,b in ((1,1),(2,1),(1,2),(1,9),(7,3)):
                check_witness(d,k,a,b,p,q)
                count+=1
            assert isclose(support(d,k,1,0),1)
            assert isclose(support(d,k,0,1),k/d)
            assert isclose(joint_pass(d,d),2/(d+1))
    fixed, pooled=check_pooled_counterexample()
    print(f"PASS: {count} strict weight cases in dimensions 2..7, all intermediate k.")
    print("PASS: exact integer overlap/plane Gram matrices and endpoint identities.")
    print("PASS: spectral optimization and cyclic-instrument trace preservation/fidelities.")
    print("PASS: pooled allocation counterexample by rational square bounds.")
    print(f"isolated two-note joint success {fixed:.12f}")
    print(f"pooled two-note success at least {pooled:.12f}")
    for k in (1,2,4):
        print(f"d=4, k={k}, active f=0.9, largest fallback g={((sqrt(.9)+sqrt((4*k-1)*.1))**2/16):.12f}")
