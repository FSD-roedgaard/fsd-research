"""Verify the global fidelity benchmark by a direct symmetric third moment."""
import itertools
import math
import numpy as np

for d in range(2,7):
    basis=list(itertools.product(range(d),repeat=3)); index={x:i for i,x in enumerate(basis)}
    sym=np.zeros((d**3,d**3))
    for column,x in enumerate(basis):
        for perm in itertools.permutations(range(3)):
            sym[index[tuple(x[j] for j in perm)],column]+=1/6
    eff=(d/math.comb(d+2,3))*sym.reshape((d,)*6).transpose(3,1,2,0,4,5).reshape(d**3,d**3)
    for k in range(1,d+1):
        keep=[i for i,x in enumerate(basis) if x[-1]<k]
        G=eff[np.ix_(keep,keep)]
        vals,vec=np.linalg.eigh(G); actual=vals[-1]
        g=d+k+5
        theory=(g+math.sqrt(g*g-8*(d+2)))/(2*(d+1)*(d+2))
        assert abs(theory-actual)<2e-14
        phi=np.zeros(d**3);phi[keep]=vec[:,-1]
        rho_R=phi.reshape(d,-1)@phi.reshape(d,-1).T
        reduced=np.zeros((d,d),complex)
        for a in range(d):
            for b in range(d):
                U=np.roll(np.diag(np.exp(2j*np.pi*b*np.arange(d)/d)),a,axis=0)
                reduced += U.conjugate()@rho_R@U.T/d**2
        assert np.linalg.norm(reduced-np.eye(d)/d)<3e-14
        if k==d: assert abs(theory-2/(d+1))<2e-14
    print('d=%d: %d compressed third-moment spectra and trace-preserving seed averages agree'%(d,d))
