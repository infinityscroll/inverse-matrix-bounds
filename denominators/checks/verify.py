"""Standalone verifier for a matrix certificate. Standard library only.

Check |w| >= 0, its unit coordinate, and D|w| = m1 exactly. Prove det D=m
modulo enough distinct primes to exceed twice the row norm bound. The
determinant is computed independently with modular elimination.
"""
from json import loads
from pathlib import Path
from math import isqrt
import sys


def require(test,label):
    if not test:
        raise ValueError(label)


def moddet(D,p):
    a=[r[:] for r in D]
    n=len(a)
    z=1
    for i in range(n):
        j=next((j for j in range(i,n) if a[j][i]),None)
        if j is None:
            return 0
        if i!=j:
            a[i],a[j]=a[j],a[i]
            z=-z
        z=z*a[i][i]%p
        inv=pow(a[i][i],-1,p)
        v=a[i][i+1:]
        for j in range(i+1,n):
            x=a[j][i]
            if x:
                y=x*inv%p
                a[j][i+1:]=[(c-y*b)%p for b,c in zip(v,a[j][i+1:],strict=True)]
    return z


def verify(F):
    n,j,m=F["order"],F["unit_index"],F["target"]
    D,w=F["matrix"],F["numerator"]
    require(all(type(z)==int for z in (n,j,m)) and n>0 and m>0 and 0<=j<n,"header")
    require(len(D)==len(w)==n and all(len(r)==n for r in D),"dimensions")
    require(all(type(b)==int and b in (0,1) for r in D for b in r),"binary")
    require(all(type(b)==int and b>=0 for b in w) and w[j]==1,"unit")
    bound=1
    for row in D:
        require(sum(z for z,b in zip(w,row,strict=True) if b)==m,"row sum")
        bound*=sum(row)
    H=isqrt(bound)
    require(m<=H,"row norm bound")
    P,p,count=1,1000000007,0
    while P<=2*H:
        while any(p%i==0 for i in range(3,isqrt(p)+1,2)):
            p+=2
        require(moddet(D,p)==m%p,"modular determinant")
        P*=p
        count+=1
        p+=2
    print("Verified order",n,"target",m,"primes",count,"CRT bits",P.bit_length())
    return True


if __name__=="__main__":
    verify(loads(Path(sys.argv[1]).read_text()))
