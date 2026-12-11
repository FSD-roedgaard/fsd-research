"""Replay deterministic matrix, optimization and Qiskit checks for the flagged-erasure theorem.

Requires Python 3, NumPy, SciPy and Qiskit. No external services. Invoke with
--write-qasm PATH to export the example premeasurement (erasure and decoding
are simulated separately). Standard output is the machine-readable run record.
"""
import argparse
import json
import math
import platform

import numpy as np
import qiskit
import scipy
from qiskit import QuantumCircuit, qasm3
from qiskit.quantum_info import Operator
from scipy.optimize import minimize

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.diag([1, -1]).astype(complex)
SEED = 20261203
rng = np.random.default_rng(SEED)


def kron_all(terms):
    a = np.array([[1]], dtype=complex)
    for term in terms:
        a = np.kron(a, term)
    return a


def clifford(k):
    m = k // 2
    ops = []
    for i in range(m):
        for op in (X, Y):
            ops.append(kron_all([Z] * i + [op] + [I2] * (m-i-1)))
    if k % 2:
        ops.append(kron_all([Z] * m))
    return np.array(ops)


def psqrt(a):
    eig, vec = np.linalg.eigh(a)
    assert eig.min() >= -1e-12
    # Eigenvalues below machine-scale noise occur for projectors.
    eig[np.abs(eig) < 2e-14] = 0
    return np.einsum("ij,j,kj->ik", vec, np.sqrt(np.maximum(eig, 0)), vec.conj(), optimize=False)


def instrument(ops, coords):
    observed = np.tensordot(coords, ops, axes=1)
    identity = np.eye(observed.shape[0])
    return [[psqrt((identity + sign * observed)/2)] for sign in [-1, 1]]


def random_instrument(d):
    # Two Kraus labels per recorded output, kept indistinguishable in decoding.
    a = rng.normal(size=(6*d, d)) + 1j*rng.normal(size=(6*d, d))
    v, _ = np.linalg.qr(a)
    ks = v.reshape(6, d, d)
    return [ks[i:i+2] for i in range(0, 6, 2)]


def direct_score(ops, probs, premeasurement, q, visibility=1.0):
    # Explicitly propagate both physical states through each outcome and
    # channel, then optimize each block using the Helstrom trace norm.
    d = len(ops[0])
    ident = np.eye(d)
    success = 0.
    for op, prior in zip(ops, probs):
        for kraus in premeasurement:
            states = []
            for bit in [-1, 1]:
                rho = (ident + bit*op)/d
                states.append(sum(np.einsum("ab,bc,dc->ad", K, rho, K.conj(), optimize=False) for K in kraus))
            diff = (states[0]-states[1])/2
            total = (states[0]+states[1])/2
            mass = np.trace(total).real
            bias_if_lost = abs(np.trace(diff).real)
            surviving_diff = visibility*diff + (1-visibility)*np.trace(diff)*ident/d
            bias_if_received = np.abs(np.linalg.eigvalsh(surviving_diff)).sum()
            success += prior*(mass + q*bias_if_lost + (1-q)*bias_if_received)/2
    assert np.isfinite(success) and 0.5-1e-10 <= success <= 1+1e-10
    return float(success)


def fair(k, q):
    s = 1-q
    h = k-1
    if q >= h/k:
        return np.ones(k)/math.sqrt(k), 1/math.sqrt(k)
    bias = math.sqrt(s*s+q*q/h)
    return np.full(k, q/(h*bias)), bias


def biased(p, q, visibility=1.0):
    a, b = p, 1-p
    classical = math.hypot(a, b)
    v = (1-q)*visibility
    if q <= v and q+v > 0:
        h1, h2 = math.hypot(q*a, v*b), math.hypot(q*b, v*a)
        if h1+h2 > classical:
            return np.array([q*a/h1,q*b/h2]), h1+h2
    return np.array([a,b])/classical, classical


def weighted_bias(t, p, q):
    squared = np.array(t)**2
    return np.dot(p, q*np.abs(t) + (1-q)*np.sqrt(np.maximum(0,1-squared.sum()+squared)))


def qiskit_example(out_path):
    k, q = 2, .25
    t, target = fair(k,q)
    r = np.linalg.norm(t)
    theta = math.acos(r)
    circuit = QuantumCircuit(2, name="Diagonal weak instrument")
    circuit.ry(-math.pi/4, 0)
    circuit.ry(theta, 1)
    circuit.cry(math.pi-2*theta, 0, 1)
    circuit.ry(math.pi/4, 0)
    unitary = Operator(circuit).data
    # Ancilla initially |0>, high-order qubit in Qiskit's ordering.
    premeasurement = [[unitary[0:2,0:2]], [unitary[2:4,0:2]]]
    value = direct_score([X,Z], [.5,.5], premeasurement, q)
    assert abs(value-(1+target)/2)<2e-14
    if out_path:
        measured = QuantumCircuit(2,1)
        measured.compose(circuit, inplace=True)
        measured.measure(1,0)
        with open(out_path, 'w', encoding='utf-8') as out:
            out.write(qasm3.dumps(measured))
    return {"score": value, "store_only": 1-q/2, "classical_only": (1+1/math.sqrt(2))/2}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-qasm")
    args = parser.parse_args()
    max_residual, worst_random_excess = 0., -math.inf
    checks = random_checks = weighted_checks = 0
    for k in range(2,9):
        ops = clifford(k)
        priors = np.ones(k)/k
        for q in [0., .05, .25, .49, .5, 1-1/k, .85, 1.]:
            t, bound = fair(k, q)
            success = direct_score(ops, priors, instrument(ops,t), q)
            max_residual = max(abs(success-(1+bound)/2),max_residual)
            checks += 1
            for _ in range(2):
                observed = direct_score(ops, priors, random_instrument(len(ops[0])), q)
                worst_random_excess = max(worst_random_excess, observed-(1+bound)/2)
                random_checks += 1
    # Deliberately asymmetric and near-degenerate priors; flagged depolarization
    # is evaluated on an actual 2-dimensional output.
    ops = np.array([X,Z])
    for p in [.001,.07,.3,.5,.81,.997]:
        for q in [0.,.1,.25,.49,.5,.8,1.]:
            for visibility in [0.,.3,.74,.95,1.]:
                t, bound = biased(p,q,visibility)
                success=direct_score(ops,[p,1-p],instrument(ops,t),q,visibility)
                max_residual = max(abs(success-(1+bound)/2),max_residual)
                checks += 1
                observed = direct_score(ops,[p,1-p],random_instrument(2),q,visibility)
                worst_random_excess = max(worst_random_excess, observed-(1+bound)/2)
                random_checks += 1
    # Verify the prior-independent threshold numerically for higher dimensions.
    for k in [3,5,7]:
        p = np.arange(1,k+1,dtype=float)**2
        p /= p.sum()
        c = p/np.linalg.norm(p)
        for q in [.11, (k-1)/k-.035, (k-1)/k, .99]:
            controls = np.concatenate([q*p,(1-q)*p])
            def constraints(z):
                t, u = z[:k], z[k:]
                return np.r_[1-t@t, 1-t@t+t*t-u*u]
            def jac(z):
                t, u = z[:k], z[k:]
                result = np.zeros((k+1,2*k))
                result[:,:k] = -2*t
                for i in range(k):
                    result[i+1,i] = 0
                    result[i+1,k+i] = -2*u[i]
                return result
            opt = minimize(lambda z:-np.dot(controls,z), np.r_[c*.65, np.ones(k)*.6],
                           jac=lambda z:-controls, method="SLSQP",
                           bounds=[(0,1)]*(2*k),
                           constraints=[{"type":"ineq","fun":constraints,"jac":jac}],
                           options={"ftol":1e-11,"maxiter":600})
            assert opt.success, (k,q,opt.message)
            assert constraints(opt.x).min() > -1e-9
            best = -opt.fun
            at_boundary = weighted_bias(c,p,q)
            if q >= (k-1)/k:
                assert abs(best-at_boundary) < 1e-8
            else:
                assert best > at_boundary+1e-8
            weighted_checks += 1
    # The Haar integral is independently evaluated using fixed Gauss quadrature.
    nodes, weights = np.polynomial.legendre.leggauss(128)
    x = (nodes+1)/2
    weights /= 2
    haar_diff = 0.
    for r in [.01,.43,.8,.94,.995]:
        num = np.dot(weights,np.sqrt(1-r*r+(r*x)**2))
        formula = .5+(1-r*r)*math.atanh(r)/(2*r)
        haar_diff = max(haar_diff, abs(num-formula))
    assert max_residual<4e-12 and worst_random_excess<1e-11 and haar_diff<2e-12
    output = {"python":platform.python_version(),"numpy":np.__version__,"scipy":scipy.__version__,
              "qiskit":qiskit.__version__,"seed":SEED,"matrix_achievability_checks":checks,
              "max_achievability_abs_error":max_residual,"random_coarse_instruments":random_checks,
              "largest_random_excess_over_theorem":worst_random_excess,
              "weighted_threshold_numerical_checks":weighted_checks,"haar_integral_max_error":haar_diff,
              "qiskit_example":qiskit_example(args.write_qasm),"physical_experiment":"NOT RUN"}
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
