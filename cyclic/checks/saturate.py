"""Saturate the det-four system, then encode the exceptional columns.
This file is a test of the algebra and the binary overhead construction,
not a claim that the asymptotic improvement is economical at small sizes.
"""
from chain import sign_poly,golay,cyclic,dot,det
from prescribe import Family
from functools import lru_cache


def halves(P):
    C=cyclic(P,'chain')
    a,d=len(P),len(P[0])
    N,D=2*a+2,d*a
    L=d*N
    h=2*L
    q=[int(i==d-1)-int(i==L+d-1) for i in range(h)]
    B=[[(1-v)//2 for v in r[:-1]]+[r[-1],1] for r in C]
    B+=[[1]*h+[0,2],q+[0,0]]
    def lift(t,s):
        w=[0]*L
        for j in range(1,a+1):
            for i in range(d):
                w[j*d+i]=P[j-1][i][0]
                if s:
                    w[(j+a)*d+i]=P[j-1][i][0]
        for i in range(d):
            w[(N-1)*d+i]=(-1)**i
            w[i]=(-1)**i if s else int(i==d-1)
        z=w+w+[t,s]
        M=[dot(row,z) for row in B]
        assert not any(x%2 for x in M)
        M=[v//2 for v in M]
        # Separate the sum and the two V spikes of magnitude D.
        c=(sum(w)+s)//2
        assert sum(w)+s==2*c+1
        sp=[0]*(h+2)
        for j in ([0,a] if s else [0]):
            k=((j-1)%N)*d
            sp[k]=-1
            sp[k+L]=1
        sm=[1]*h+[2,0]
        R=[v-c*y-(D//2)*b for v,y,b in zip(M,sm,sp,strict=True)]
        assert max(map(abs,R))<=d+1
        return M,R,(c,sm),(D//2,sp)
    a1=lift(1,0)
    a2=lift(0,1)
    A=[r[:-2]+[a1[0][i],a2[0][i]] for i,r in enumerate(B)]
    pieces=[(a1[1],a1[2],a1[3]),(a2[1],a2[2],a2[3])]
    return A,pieces


@lru_cache(None)
def family(m):
    return Family(sign_poly(*golay(m),2))


def multiplier(target):
    """Binary matrix B of determinant 1, with (B^-1)[i,j]=target."""
    m=1
    while abs(target)>2*((2*m)**(4*(m+1))-1):
        m*=2
    F=family(m)
    base=F.encode(1)
    output=F.encode(target)
    h=F.h
    k=4*F.k
    C=[v+[0]*k for v in base]
    for row in output[h:-1]:
        C.append(row[:h+1]+[0]*k+row[h+1:])
    assert len(C)==F.order+k
    return C,len(C)-2,F.order-1


class Extend:
    def __init__(self,A):
        self.A=[r[:] for r in A]
        self.n=len(A)
    def add(self,M):
        n=len(self.A)
        for r in self.A:
            r+=[0]*len(M)
        for r in M:
            self.A.append([0]*n+r)
        return n
    def neg(self,i):
        j=self.add([[1]])
        self.A[j][i]=1
        return j
    def gain(self,col,t):
        C,i,j=multiplier(-t)
        p=self.add(C)
        self.A[p+j][col]=1
        return p+i
    def code(self,col,coeff):
        # Encode a bounded column as an integer combination of signed
        # powers of two. Use -x, +x to copy x, then two equal rows per
        # power, both with fresh pivots.
        v=list(coeff)
        f=col
        g=self.neg(self.neg(col))
        while any(v):
            for t,r in enumerate(v):
                assert self.A[t][f]==0
                self.A[t][f]=r%2
            v=[-(r//2) for r in v]
            if any(v):
                i=self.add([[1,0],[0,1]])
                for row in self.A[i:i+2]:
                    row[f]=row[g]=1
                f,g=i,i+1


def binary(A,pieces):
    h=len(A)-2
    calc=Extend([r[:h]+[0,0] for r in A])
    for i,v in enumerate(A[-1][:h]):
        if v<0:
            j=calc.neg(i)
            calc.A[h+1][i]=0
            calc.A[h+1][j]=1
    for t,piece in enumerate(pieces):
        calc.code(h+t,piece[0])
        for target,column in piece[1:]:
            if target:
                c=calc.gain(h+t,target)
                calc.code(c,column)
    return calc.A


def check(P,expand):
    D=len(P)*len(P[0])
    A,pieces=halves(P)
    h=len(A)-2
    Z=D**(h//2)-1
    def verify(B):
        assert abs(det(B))==1
        minor=[r[:h]+r[h+1:] for k,r in enumerate(B) if k!=h+1]
        assert abs(det(minor))==Z
    verify(A)
    order=0
    if expand:
        B=binary(A,pieces)
        assert all(len(r)==len(B) and set(r)<={0,1} for r in B)
        verify(B)
        order=len(B)
    print(len(P),len(P[0]),h,Z.bit_length(),order,flush=True)


def main():
    print("saturation length width h bits-Z padded-order-or-0")
    for a,d in [(1,2),(2,2),(4,2),(1,4),(2,4),(8,2),(16,2),(10,2),
                (8,4),(2,8),(4,8),(1,16),(32,2)]:
        check(sign_poly(*golay(a),d), (a,d) in [(1,2),(2,2),(2,4),(8,2)])
    for t in [-1,0,1,2,3,478,-509,512,-850,1000000,10**25+7]:
        M,i,j=multiplier(t)
        assert det(M)==1
        assert (-1)**(i+j)*det([r[:i]+r[i+1:] for k,r in enumerate(M) if k!=j])==t
    print("11 signed multipliers passed")


if __name__=='__main__':
    main()
