"""Check both signs, zero, full interval control and the unequal-quota lift."""
from itertools import product
from chain import det, dot
from fast import Family, unit_ladder, unit_open
from denominator import ladder
from json import dumps
import sys


def interval(seed,targets):
    f=Family(*seed)
    g=f.g
    prior=None
    s=0
    for n,t in enumerate(targets(f.S)):
        U=g.encode(f.rounded(t,force_random=bool(n%2)))
        A=[row+[0]*(g.size-1) for row in f.B]+[a+b for a,b in zip(U,g.T,strict=True)]
        if prior is not None:
            delta={j for j,(r,p) in enumerate(zip(A,prior,strict=True)) if r!=p}
            assert delta<=set(range(len(f.B),len(f.B)+f.k))
        prior=A
        if t and not s:
            s=det(A)//t
            assert s in (-1,1)
        assert det(A)==s*t
        # Complete the (n-1)-row restriction using the unit selector.
        D=A[:]
        D[len(f.B)]=f.q+[0]*(g.size-1)
        assert abs(det(D))==1
    return n+1


def neighbors(d):
    # Split unit into two variables and extend the second by a chain.
    A,w,i=ladder(d)
    B=[r+[r[i],0,0] for r in A]
    B.extend([[0]*len(w)+[1,1,0],[0]*len(w)+[0,1,1]])
    signs=[int(v<0) for v in w]+[1,0,1]
    C=[[x^y for x,y in zip(r,signs,strict=True)] for r in B]+[signs]
    for a,b in product(range(4), repeat=2):
        v=[(a+b)*abs(x) for x in w]+[b,b,b]
        v[i]=a
        assert all(dot(r,v)==a*d+b*(d+1) for r in C)
    # In addition verify rank by a unit subminor of the homogeneous system.
    assert abs(det([[x for j,x in enumerate(row) if j not in (i,len(w))]
                    for row in B]))==1


def exercise():
    count=0
    for b in (1,2,4,8,13,33):
        count+=interval(unit_ladder(b),lambda S:range(-S,S+1))
    print(count,"targets from complete balanced intervals, unit minors verified")
    for d in range(1,220):
        neighbors(d)
    print("219 adjacent-degree systems, 3504 nonnegative combinations and unit minors")
    for a in range(16,20001):
        from math import isqrt
        q=isqrt(a)//2
        d=(a+q-1)//q-2
        assert q*(d+1)<a<(q+1)*d
    print("gap inequalities for counts 16 through 20000")


def certificate(target):
    f=Family(*unit_open(2))
    F=f.realize(target)
    print(dumps(F,separators=(",",":")))


if __name__=="__main__":
    if len(sys.argv)>1:
        certificate(int(sys.argv[1]))
    else:
        exercise()
