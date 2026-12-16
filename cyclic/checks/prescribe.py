"""Binary determinants with a fixed seed. Example for a 109 by 109 matrix:
python3 -B checks/prescribe.py 10 123456789012345678901234567890 > matrix.json
The positional arguments are Golay length and signed target. No third-party
packages. With no arguments, run construction and regression tests.
"""
from math import gcd
from chain import normalized, cyclic, golay, sign_poly, relation, det, dot, transpose
import argparse
import json


def bezout(c):
    d,v = 0,[]
    for x in c:
        a,b = d,x
        s,t,u,w = 1,0,0,1
        while b:
            q = a//b
            a,b = b,a-q*b
            s,t,u,w = u,w,s-q*u,t-q*w
        d = abs(a)
        v = [(1 if a>0 else -1)*z for z in [s*z for z in v]+[t]]
        if d==1:
            break
    v+=[0]*(len(c)-len(v))
    assert d == dot(v,c) == 1
    return v


class Family:
    """Precompute the rounded row lifting map for a primitive binary seed.
    Instead of projecting orthogonally, use the last coordinate transversal,
    which works for |target| <= |c[-1]|. The h-by-h pivot block is invertible.
    """
    def __init__(self,P):
        self.B=normalized(cyclic(P))
        self.c=relation(self.B)
        self.rad=abs(self.c[-1])
        self.h=h=len(self.B)
        self.bt=transpose(self.B)
        self.r=bezout(self.c)
        # If A is B without the last column, then A^T u = r[:h].
        # Store u in the common denominator det A = c[-1].
        z=relation([v+[-s] for v,s in zip(self.bt[:h],self.r[:h],strict=True)])
        self.u=z[:-1]
        assert z[-1]==self.c[-1]
        assert all(dot(v,self.u)==t*self.c[-1]-int(i==h)
                   for i,(v,t) in enumerate(zip(self.bt,self.r,strict=True)))
        self.k=0
        while 4**self.k < 3*h+4:
            self.k+=1
        self.order=1+h+4*self.k

    def encode(self,target):
        if abs(target)>self.rad:
            raise ValueError(f"Absolute target exceeds certified radius {self.rad}.")
        # The final Schur row will be minus the row we encode.
        t=-target
        h,k,n=self.h,self.k,self.order
        v=[(2*((t*x) if self.c[-1]>0 else -t*x)+self.rad)//(2*self.rad)
           for x in self.u]
        q=[t*s-dot(b,v) for s,b in zip(self.r,self.bt,strict=True)]
        assert dot(q,self.c)==t and 2*max(map(abs,q))<=2+h
        bits=[]
        for _ in range(2*k):
            bits.append([x%2 for x in q])
            q=[-(x//2) for x in q]
        assert not any(q)
        A=[v+[0]*(4*k) for v in self.B]
        for j in reversed(range(2*k)):
            for i in range(2):
                p=n-2-2*j
                row=bits[j]+[0]*(4*k)
                row[p+i]=1
                if j+1<2*k:
                    row[p-2]=row[p-1]=1
                A.append(row)
        A.append([0]*(n-2)+[1,0])
        assert len(A)==n and all(len(v)==n and set(v)<={0,1} for v in A)
        return A


def minor_test(family,A,all_columns=False):
    # The independent solve uses the original last column as its free one,
    # moving it past all the auxiliary columns before computing the minors.
    j=family.h
    v=relation([r[:j]+r[j+1:]+[r[j]] for r in A[:-1]])
    assert v[:j]+v[-1:]==family.c
    assert gcd(*v)==1
    if all_columns:
        for j,x in enumerate(family.c):
            assert abs(det([r[:j]+r[j+1:] for r in A[:-1]]))==abs(x)


def check():
    print("length width order certified-radius tested-targets")
    for a,d in [(1,2),(2,2),(1,4),(4,2),(8,2),(10,2)]:
        f=Family(sign_poly(*golay(a),d))
        m=f.rad
        targets=range(-m,m+1) if (a,d)==(1,2) else sorted({
           -m,-m+1,-m//3,-1,0,1,m//3,m-1,m,
           123456789012345678901234567890%m})
        for b in targets:
            A=f.encode(b)
            assert det(A)==b
            if b in (-m,0,1,m):
                minor_test(f,A,all_columns=(a,d)==(1,2))
        print(a,d,f.order,m,len(targets),flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("length",type=int,nargs="?")
    ap.add_argument("target",type=int,nargs="?")
    ap.add_argument("--width",type=int,default=2)
    args=ap.parse_args()
    if args.length is None:
        check()
    else:
        if args.length<=0 or args.width<2 or args.width&(args.width-1):
            ap.error("Use a positive supported length and a power-of-two width >=2.")
        F=Family(sign_poly(*golay(args.length),args.width))
        if args.target is None:
            print("order",F.order,"certified radius",F.rad)
        else:
            A=F.encode(args.target)
            assert det(A)==args.target
            print(json.dumps(A))
