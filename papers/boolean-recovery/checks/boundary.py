"""Exact examples at k=1 and at mass zero."""
import sympy as s
if not __debug__:raise RuntimeError("Use assertions.")
R=s.diag(s.Rational(1,2),0)
S=s.ones(2)/4
def risk(P,Q):
    return ((P+Q).trace()-sum(abs(l)*m for l,m in (P-Q).eigenvals().items()))/2
e=(1-1/s.sqrt(2))/2
assert s.simplify(risk(R,S)-e)==0 and risk(S,R)==e and e>0
assert R.rank()==S.rank()==1 and (R+S).rank()==2
assert R*S!=S*R
assert risk(R+S,s.zeros(2))==0 and risk(s.zeros(2),s.zeros(2))==0
print("PASS positive one-bit equality with distinct nonorthogonal lines. Risk",e)
print("PASS constant rule and zero-mass risk")
