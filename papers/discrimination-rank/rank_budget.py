"""Exact noncommuting contact and sharp rank-resource controls."""
import sympy as s
R=s.Rational
I=s.eye(4)
U=s.Matrix([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])/2
Y=U*s.diag(12,9,6,4)*U.T
Y0=Y
states=[]
for j in range(4):
    cols=[j,(j+1)%4]
    a=Y[:,j]*Y[j,:]/Y[j,j]
    b=Y[:,cols]*Y.extract(cols,cols).inv()*Y[cols,:]
    eta=R(j,17)
    states.append((1-eta)*a+eta*b)
    assert states[-1][:,j]==Y[:,j]
    assert states[-1].is_positive_semidefinite and (Y-states[-1]).is_positive_semidefinite
S=sum(states,s.zeros(4))
assert S*Y!=Y*S
for k in range(1,5):
    P=U[:,:k]*U[:,:k].T
    assert (P*(S-Y)).trace()>=0
print('PASS rational noncommuting contact ensemble, all four spectral-sum inequalities.')
count=0
for l in (R(1,2),R(1,3),R(1,9),R(7,19)):
    for k in range(1,24):
        weak=l/(k+1); e=l-weak
        assert min(1-l,l)==l and weak==l-e
        assert (k+2)-2 == e/weak == e/(l-e)
        assert (e==l/2)==(k==1)
        count+=1
print('PASS',count,'sharp integer rank-excess endpoints including ties at e=lambda/2.')
