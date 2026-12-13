"""Independent integer audit. Sieve and Legendre valuations only, no factorials or logs."""
from fractions import Fraction as F

if not __debug__:raise SystemExit('Enable Python assertions.')
def primes(N):
    ok=bytearray([1])*(N+1)
    for i in range(2,N+1):
        if ok[i]:
            yield i
            ok[i*i:N+1:i]=bytearray(len(range(i*i,N+1,i)))
def val(n,p):
    e=0
    while n:
        n//=p
        e+=n
    return e
def integer(parts,ps):
    y=1
    N=sum(parts)
    for p in ps:
        if p>N:break
        e=val(N,p)-sum(val(a,p) for a in parts)
        assert e>=0
        y*=p**e
    return y
def run(N,A,r):
    assert N>A>0 and A%7==0
    t=A//7
    ps=list(primes(N))
    coords=[[A,N-A],[3*t,N-3*t],[3*t,4*t],[t,2*t,2*t,2*t],[t]*7]
    C,D,P,Q,R=map(lambda b:integer(b,ps),coords)
    c,d,p,q,l=[x.bit_length()-1 for x in (C,D,P,Q,R)]
    print('N, active, checks',N,A,r,'floors',c,d,p,q,l)
    den=1<<(c-r)
    assert (c,d,p,q,l)==(28270,13952,3442,6808,9792)
    # Upper guard uses only two bits after D's leading bit.
    assert D < 5*(1<<(d-2))
    V=sum(F(h*h*(1<<(k*(r+1))),1<<power) for k,h,power in zip((1,2,3),(7,42,168),(p,q,l)))
    assert V<F(1,8) and F(16,den)+4*V+F(1,4)<1
    u=c-r-1
    m=u+3
    assert m==25016
    assert 32*(u+1)*5*(1<<(d-2))<1<<(r+10716)
    assert 3*m-7*10716==36
    print('PASS appended coordinates, dimension',m,'strict log bound 10716')
if __name__=='__main__':run(350000,3500,3256)
