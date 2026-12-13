"""Supplementary scalar search, never used to validate the theorem."""
from math import log,log1p,exp
from scipy.optimize import minimize
def H(x):
    if x==0 or x==1:return 0.0
    return -x*log(x)-(1-x)*log1p(-x)
def obj(z):
    p,e,b=[exp(x) for x in z]
    q=(p*(3+4*e)+(1-p)*4*b)/7
    t=(p*(H(e)+(1-e)*log(7))+(1-p)*(H(b)+b*log(7)))/3
    return (H(q)-t)/(H(p)-t) if H(p)>t else 1.0
for init in [(.01,1e-8,1e-6),(.005,1e-5,1e-5),(.02,1e-9,1e-7)]:
    res=minimize(obj,[log(x) for x in init],method="Nelder-Mead",bounds=[(-15,-1),(-30,-1),(-30,-1)],
                 options={"xatol":1e-6,"fatol":1e-14,"maxiter":3000})
    print("start",init,"status",res.status,"estimate",format(res.fun,".13f"),"params",*(format(exp(x),".7g") for x in res.x))
    assert 0.42729<res.fun<0.42731
print("PASS local numerical reproduction, no optimality claim")
