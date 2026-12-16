"""Unimodular matrices over an integer interval. See the integer-cube theorem.
The construction is independent of the skew blocks used by chain.py.
"""
from chain import det, poly_check, golay, sign_poly, relation
from math import gcd


def box(P,r):
    poly_check(P)
    assert r >= 1 and type(r) is int
    a,d=len(P),len(P[0])
    N=2*a+2
    L=d*N
    g=[int(j==0) for j in range(L)]
    # q=(e^T + r e^T T, -r e^T T)
    u=[0]*L
    for j in range(1,a+1):
        u[(N-j)*d:(N-j+1)*d]=[r*x for x in P[j-1][d-1]]
    q=[x+int(j==d-1) for j,x in enumerate(u)]+[-x for x in u]
    C=[[0]*(2*L) for _ in range(2*L)]
    for t in range(N):
        for i in range(d):
            row=d*t+i
            si=1 if t else -1
            ii=i if t else (i-1)%d
            C[row][d*t+ii]=si
            C[L+row][L+d*t+ii]=si
            for j in range(1,a+1):
                f=((t-j)%N)*d
                b=((t+j+1)%N)*d
                for k in range(d):
                    x=si*r*P[j-1][ii][k]
                    C[row][f+k]=C[L+row][f+k]=x
                    C[row][L+f+k]=C[L+row][L+f+k]=-x
                    y=r*P[j-1][k][i]
                    C[row][b+k]=C[row][L+b+k]=y
                    C[L+row][b+k]=C[L+row][L+b+k]=-y
    return [v+[x] for v,x in zip(C,g+[-x for x in g],strict=True)]+[q+[0]]


def check(P,r):
    a,d=len(P),len(P[0])
    A=box(P,r)
    h=len(A)-1
    Z=(4*r*r*d*a)**(h//2)-1
    assert len(A)==4*d*(a+1)+1
    assert all(len(row)==len(A) and max(map(abs,row))<=r for row in A)
    c=relation(A[:-1])
    assert gcd(*c)==1 and abs(c[-1])==Z
    assert abs(sum(x*y for x,y in zip(A[-1],c,strict=True)))==1
    assert abs(det(A))==1
    print(a,d,r,len(A),Z.bit_length(),1,flush=True)


def main():
    print("a d r order bits-Z absdet")
    for a,d,r in [(1,2,1),(2,2,1),(2,4,1),(4,4,1),(4,2,2),(8,2,3),
                  (10,2,1),(10,2,2),(16,2,1),(1,8,2**30+1),(2,4,17),(1,2,987654321),(32,2,1)]:
        check(sign_poly(*golay(a),d),r)


if __name__=="__main__":
    main()
