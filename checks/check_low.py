"""Small exact implementation of the modular anchor construction in low.tex.

The implementation enumerates possible choices for finite examples. It does
not assert that exhaustive enumeration is an efficient general algorithm.
"""
from check_denominators import determinant,mul
from itertools import product,combinations
from random import Random
from math import gcd,isqrt


def transpose(A):
    return [list(r) for r in zip(*A,strict=True)]


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def nextprime(x):
    while True:
        x+=1
        if all(x%i for i in range(2,isqrt(x)+1)):return x


def col_gcd(cols,k):
    return gcd(*(determinant(M) for M in combinations(cols,k)))


def coeff(cols,z):
    return [determinant(cols[:j]+[z]+cols[j+1:]) for j in range(len(cols))]


def build(A,rand):
    columns=transpose(A)
    n=len(columns)
    k=len(A)
    ix=[j for j,c in enumerate(columns) if any(c)]
    nz=[columns[j] for j in ix]
    if len(nz)<k:return
    chosen=max(combinations(range(len(nz)),k),key=lambda I: abs(determinant([nz[i] for i in I])))
    pivot=[nz[j] for j in chosen]
    det=determinant(pivot)
    if not det:return
    D=abs(det)
    signs=1 if det>0 else -1
    if n==k:return
    pred=[[signs*t for t in coeff(pivot,a)] for a in nz]
    assert all(max(map(abs,p))<=D for p in pred)
    new=[i for i in range(len(nz)) if i not in chosen]
    g=col_gcd(nz,k)
    for i in new[:]:
        if col_gcd(pivot+[nz[j] for j in new if j!=i],k)==g:new.remove(i)
    anchors=list(chosen)+new
    prev=D
    indices=[]
    for j in range(1,len(new)+1):
        cur=col_gcd(pivot+[nz[s] for s in new[:j]],k)
        indices.append(prev//cur)
        assert prev>cur and prev%cur==0
        prev=cur
    assert prev==g
    controls=[]
    for j in new:
        v=[0]*len(nz)
        v[j]=D
        for h,i in enumerate(chosen):v[i]=-pred[j][h]
        assert not any(mul(transpose(nz),v))
        controls.append(v)
    btests=list(product((0,1),repeat=len(nz)))
    eligible=[]
    invalid=set()
    delta=set()
    intended=set()
    for b in btests:
        xp=[b[j] for j in chosen]
        yD=mul(pred,xp)
        if yD==[D*e for e in b]:intended.add(b)
        if any(yD[j]!=D*b[j] for j in anchors):
            v=tuple(mul(controls,b));assert any(v)
            invalid.add(v)
            continue
        assert all(t%D==0 for t in yD)
        y=[x//D for x in yD]
        eligible.append(b)
        z=tuple(mul(transpose(nz),[a-c for a,c in zip(b,y)]))
        if not any(z):assert b in intended
        else:
            assert b not in intended
            delta.add(z)
    p=nextprime(1<<len(anchors))
    while any(not any(u%p for u in v) for v in invalid):p=nextprime(p)
    for _ in range(1000):
        h=[rand.randrange(p) for _ in controls]
        if all(dot(v,h)%p for v in invalid):break
    else:raise ValueError('no separator')
    u=[sum(z*v[i] for z,v in zip(h,controls)) for i in range(len(nz))]
    assert all((dot(b,u)%p==0)==(b in eligible) for b in btests)
    for _ in range(1000):
        t=[rand.randint(1,2*len(delta)+1) for _ in range(k)]
        if all(dot(v,t) for v in delta):break
    else:raise ValueError('no separating vector')
    alpha=mul(nz,t)
    whole=mul(transpose(nz),alpha)
    for r in product(*(range(d) for d in indices)):
        y=[a-sum(z*nz[j][i] for j,z in zip(new,r)) for i,a in enumerate(whole)]
        c=coeff(pivot,y)
        if all(z%D==0 for z in c):break
    else:raise ValueError('no correction')
    beta=[0]*len(nz)
    for i,z in zip(new,r):beta[i]=z
    for i,z in zip(chosen,c):beta[i]=z//det
    assert mul(transpose(nz),beta)==whole
    f=[p*(x-y)+z for x,y,z in zip(alpha,beta,u)]
    test=[sum(map(abs,f))+1]*n
    for i,z in zip(ix,f):test[i]=z
    assert not any(mul(A,test))
    for b in product((0,1),repeat=n):
        ok=not any(x and not any(col) for x,col in zip(b,columns)) and tuple(b[j] for j in ix) in intended
        assert (dot(test,b)==0)==ok
    return D,indices,len(btests)


if __name__=="__main__":
    if not __debug__:raise RuntimeError('assertions required')
    rg=Random(329101)
    tested=active=cases=maxanchors=0
    for k in range(1,8):
        for n in range(k+1,min(k+5,11)):
            for _ in range(4):
                A=[[rg.randrange(2) for j in range(n)] for i in range(k)]
                out=build(A,rg)
                if out:
                    tested+=1
                    active+=bool(out[1]);cases+=2**n;maxanchors=max(maxanchors,len(out[1]))
    # Two independent parity checks on two disjoint triangle blocks.
    C=[[1,1,0,1],[1,0,1,0],[0,1,1,0]]
    A=[r+[0]*4 for r in C]+[[0]*4+r for r in C]
    d,h,b=build(A,rg)
    assert d==4 and h==[2,2]
    print(f"{tested} seeded full-rank examples, {cases} Boolean inputs checked.")
    print(f"{active} with extra anchors, maximum {maxanchors}.")
    print(f"Plus split triangle case Δ={d}, index factors {h}, {b} Boolean inputs.")
