"""Reduced syllables in a free product of cyclic groups of a common order."""
def words_upto(r,d,q):
    all_w=[()];level=all_w
    for _ in range(d):
        level=[v+(s,) for v in level for s in range(r*(q-1)) if not v or v[-1]//(q-1)!=s//(q-1)]
        all_w+=level
    return all_w
def parity(w,r,q):
    digits=[0]*r
    for s in w:
        i,a=divmod(s,q-1);digits[i]=(digits[i]+a+1)%q
    return sum(a*q**i for i,a in enumerate(digits))
def inverse(w,q):
    return tuple(i*(q-1)+q-2-a for i,a in [divmod(s,q-1) for s in w[::-1]])
def product(x,y,q):
    k=0
    while k<min(len(x),len(y)) and x[k]==y[k]:k+=1
    a=x[k:];b=y[k:]
    if a and b and a[0]//(q-1)==b[0]//(q-1):
        i,e=divmod(a[0],q-1);v=b[0]%(q-1)
        return inverse(a[1:],q)+(i*(q-1)+(v-e)%q-1,)+b[1:]
    return inverse(a,q)+b
def relabel(w,q):
    dic={};orientation={};out=[]
    for s in w:
        i,v=divmod(s,q-1);a=v+1
        k=dic.setdefault(i,len(dic))
        if 2*a!=q and i not in orientation:orientation[i]=a>q-a
        out.append(k*(q-1)+(q-a if orientation.get(i,False) else a)-1)
    return tuple(out)
def orbit(w,q):return min(relabel(w,q),relabel(inverse(w,q),q))
