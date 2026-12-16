"""Verify primitive circuits and positive denominators from integer files.

Usage: python3 -B check_denominators.py dense*.txt
Only the Python standard library is needed. All arithmetic is exact.
"""
from functools import reduce
from pathlib import Path
import math
import sys


def determinant(a):
    """Bareiss elimination with row pivoting."""
    a=[list(x) for x in a]
    n=len(a)
    assert all(len(x)==n for x in a)
    pivot=sgn=1
    for i in range(n-1):
        j=next((j for j in range(i,n) if a[j][i]),None)
        if j is None:return 0
        if j!=i:
            a[i],a[j]=a[j],a[i]
            sgn=-sgn
        x=a[i]
        for row in a[i+1:]:
            b=row[i]
            for j in range(i+1,n):
                v,r=divmod(row[j]*x[i]-b*x[j],pivot)
                assert r==0
                row[j]=v
            row[i]=0
        pivot=x[i]
    return sgn*a[-1][-1]


def mul(M,x):
    return [sum(a*b for a,b in zip(row,x,strict=True)) for row in M]


def verify(path):
    p=Path(path)
    B=[list(map(int,row.split())) for row in p.read_text().splitlines()]
    meta=p.with_suffix('.meta').read_text().splitlines()
    n,det,j,num,den=map(int,meta[0].split())
    j-=1
    assert 0<=j<n and len(B)==n and all(len(row)==n and set(row)<={0,1} for row in B)
    r=list(map(int,meta[1].split()))
    assert len(r)==n and sum(map(abs,r))==num and den==abs(det)>0
    assert determinant(B)==det
    BT=list(zip(*B,strict=True))
    y=mul(BT,r)
    assert y==[int(i==j)*den for i in range(n)]
    g=reduce(math.gcd,r)
    assert den%g==0
    c=[v//g for v in r]
    if sum(c)>0:c=[-v for v in c]
    a=[abs(v) for v in c]
    d=-sum(min(v,0) for v in c)
    z=[int(v<0) for v in c]
    A=BT[:j]+BT[j+1:]
    assert mul(A,c)==[0]*(n-1)
    assert math.gcd(*c)==1 and d>=1 and d*2>=sum(a)
    # B invertible implies A has row rank n-1.
    # The additional all-one row is independent, by the last column.
    X=[[1]*(n+1)]+[[1-2*v for v in row]+[1] for row in A]
    b=c+[-sum(c)]
    assert mul(X,b)==[0]*n and sum(map(abs,b))==2*d and math.gcd(*b)==1
    D=[[v^s for v,s in zip(row,z,strict=True)] for row in A]+[z]
    assert mul(D,a)==[d]*n and math.gcd(*a)==1
    assert abs(determinant(D))==d*g
    # Therefore D^{-1} 1 = a/d has least common denominator d.  The
    # indecomposable regular block repeats column i precisely a_i times.
    m=next(k for k in range(1,n+1) if (d<<k)**2 <=(k+1)**(k+1))
    print(f"order {n}, signed determinant {det}, row {j+1}, denominator d = {d}")
    print(f"  |det D| / d = {g}, support {n-a.count(0)}, positive denominator order bounds [{m},{n}]")
    print(f"  binary circuit length {sum(a)}, sign circuit length {sum(map(abs,b))}")
    print(f"  smallest nonzero |c_i| {min(v for v in a if v)}")
    return d


if __name__=='__main__':
    if not __debug__:raise RuntimeError("assertions required")
    if not sys.argv[1:]:raise SystemExit("provide at least one binary matrix file")
    for name in sys.argv[1:]:verify(name)
