"""Generate binary matrices of prescribed determinant using the prime construction.

No third-party packages. Without arguments, run the reproducibility tests.
Example: python3 -B checks/construct.py 31 12345678901234567890 > matrix.json
"""
if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

from math import gcd,isqrt
from check_weights import construct,determinant,dot
import argparse,json


def extended(q, R=0):
    """Return an h by h+1 matrix. R>0 gives Q, R=0 gives signs."""
    if q<3 or any(q%i==0 for i in range(2,isqrt(q)+1)):
        raise ValueError("q must be an odd prime")
    residues = {x*x%q for x in range(1,q)}
    chi = [0]+[1 if x in residues else -1 for x in range(1,q)]
    I = [[int(i==j) for j in range(q)] for i in range(q)]
    G = [[chi[(i-j)%q] for j in range(q)] for i in range(q)]
    P = [[int((i-j)%q==1) for j in range(q)] for i in range(q)]
    assert all(dot(G[i],G[j])==q*(i==j)-1 for i in range(q) for j in range(q))
    eta=chi[-1]
    if R:
        core = [[R*a-p for a,p in zip(row,P[i])]+[R,int(i==0)] for i,row in enumerate(G)]
        return core+[[R]*q+[1,0]]
    C=[[x-2*p for x,p in zip(row,P[i])] for i,row in enumerate(G)]
    def border(X):
        return [row+[1] for row in X]+[[eta]*q+[1]]
    L=[row+[0] for row in I]+[[0]*(q+1)]
    out=[]
    for sign,U in [(1,border(C)),(-1,border(G))]:
        for i,row in enumerate(U):
            terms = [x+sign*t for x,t in zip(row,L[i])]+[sign*x-t for x,t in zip(row,L[i])]
            out.append(terms+[(-1 if sign==-1 and i==0 else 1)*terms[0]])
    assert all(abs(x)==1 for row in out for x in row)
    return out


def relation(B):
    """Recover every cofactor via an independent fraction-free solve."""
    a=[row[:] for row in B]
    n=len(a)
    sign=prev=1
    for i in range(n):
        k=next(j for j in range(i,n) if a[j][i])
        if k!=i:
            a[i],a[k]=a[k],a[i]
            sign=-sign
        row=a[i]
        pivot=row[i]
        for j in range(i+1,n):
            s=a[j]
            x=s[i]
            for k in range(i+1,n+1):
                s[k],r=divmod(pivot*s[k]-x*row[k],prev)
                assert not r
            s[i]=0
        prev=pivot
    c=[0]*n+[sign*prev]
    for i in reversed(range(n)):
        c[i],r=divmod(-dot(a[i],c),a[i][i])
        assert not r
    assert all(dot(row,c)==0 for row in B)
    return c


def seed(q):
    A=extended(q)
    h=len(A)
    B=[[1]*(h+1)]+[[(1-x*y)//2 for x,y in zip(A[0],row)] for row in A[1:]]
    c=relation(B)
    assert gcd(*c)==1
    return B,c


def prescribe(B,c,T):
    if abs(T)>max(map(abs,c)):
        raise ValueError(f"Use a larger prime. This seed certifies absolute values through {max(map(abs,c))}.")
    U=construct(B,c,T)
    d=determinant(U)
    if d!=T:
        U[0],U[1]=U[1],U[0]
    if determinant(U)!=T:
        raise ArithmeticError("target failed")
    return U


def test():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    total=0
    for q in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83):
        for R in (1,3,q):
            c=relation(extended(q,R))
            assert gcd(*c)==1
        a=relation(extended(q))
        assert gcd(*a)==2**(2*q+1)
        assert abs(a[-1])%(2**(2*q+3))==2**(2*q+2)
        eta=1 if q%4==1 else -1
        assert abs(a[-2]*(1+eta*q))==abs(a[-1])
        B,c=seed(q)
        assert list(map(abs,a))==[abs(x)*2**(2*q+1) for x in c]
        if q<=7:
            for M in (extended(q),extended(q,1),B):
                z=relation(M)
                for j in range(len(z)):
                    assert abs(z[j])==abs(determinant([row[:j]+row[j+1:] for row in M]))
        total+=1
    print("Prime checks:",total,"odd primes 3 through 83. Three integer radii, sign gcd and binary conversion passed.")
    for q in [3,7,11,17,31]:
        B,c=seed(q)
        m=max(map(abs,c))
        for t in sorted({-m,-1,0,1,m//3,m}):
            U=prescribe(B,c,t)
        print("Prime",q,"binary order",len(U),"certified radius",m,"signed construction tested")


if __name__=='__main__':
    ps=argparse.ArgumentParser(description=__doc__)
    ps.add_argument('prime',type=int,nargs='?')
    ps.add_argument('target',type=int,nargs='?')
    a=ps.parse_args()
    if a.prime is None:
        test()
    else:
        B,c=seed(a.prime)
        if a.target is None:
            print(max(map(abs,c)))
        else:
            print(json.dumps(prescribe(B,c,a.target)))
