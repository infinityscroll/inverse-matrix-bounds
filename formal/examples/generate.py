"""Reproduce both conference examples with the same row orders as the proof."""
from pathlib import Path
import argparse

def matrix(n,f):
    return [[int(f(i,j)) for j in range(n)] for i in range(n)]

def blocks(A,B,C,D):
    return [x+y for x,y in zip(A,B,strict=True)]+[x+y for x,y in zip(C,D,strict=True)]

def negative(A):
    return [[-x for x in row] for row in A]

def seed(k):
    if not k:
        return [[0]]
    A=seed(k-1)
    n=len(A)
    X=blocks(A,matrix(n,lambda i,j:A[i][j]+(i==j)),
             matrix(n,lambda i,j:A[i][j]-(i==j)),negative(A))
    f=lambda i:i//2+(i%2)*n
    return matrix(2*n,lambda i,j:X[f(i)][f(j)])

def column(n,j):
    return [int(i==j) for i in range(n)]

def edge(A,b,q,d=0):
    return [row+[v] for row,v in zip(A,b,strict=True)]+[q+[d]]

def extend(A,b,q):
    return edge(matrix(len(A),lambda i,j:A[i][j]+b[i]*q[j]),b,q,1)

def bin_matrix(k):
    C=seed(k)
    m=len(C)
    w=2*m
    Id=matrix(m,lambda i,j:i==j)
    O=matrix(m,lambda i,j:0)
    A=blocks(C,C,C,negative(C))
    Q=blocks(O,negative(Id),negative(Id),O)
    W=blocks(Id,negative(Id),Id,negative(Id))
    R=matrix(w,lambda i,j:0)
    T=blocks(A,R,R,A)
    V=blocks(R,matrix(w,lambda i,j:A[j][i]),matrix(w,lambda i,j:A[j][(i+1)%w]),R)
    B=blocks(Q,W,matrix(w,lambda i,j:W[i][(j-1)%w]),Q)
    L=2*w
    def wal(s,t):
        return matrix(L,lambda i,j:int(i==j)+s*V[i][j]+t*T[i][j]+s*t*B[i][j])
    H=blocks(wal(1,1),wal(1,-1),wal(-1,1),wal(-1,-1))
    assert all(abs(x)==1 for r in H for x in r)
    h=2*L
    e=column(L,0)
    p=[row[0] for row in Q]+[0]*w
    b=p+[-v for v in p]
    q=e+[-v for v in e]
    K=edge(matrix(h,lambda i,j:(1-H[i][j])//2),b,q)
    r=[1]*h+[0]
    F=edge(K,r,r,2)
    u=column(h+2,h+1)
    D=extend(F,u,[-v for v in u])
    for j in [h+1,h,L]:
        D=extend(D,[int(row[j]==-1) for row in D],column(len(D),j))
    assert len(D)==h+6 and all(0<=x<=1 for row in D for x in row)
    return D

def int_matrix(k):
    C=seed(k)
    m=len(C)
    w=2*m
    T=matrix(w,lambda i,j:C[i//2][j//2] if i%2==j%2 else 0)
    def part(a,s,t):
        return matrix(w,lambda i,j:a*int(i==j)+s*T[i][j]+t*T[j][(i+1)%w])
    A=blocks(part(1,1,1),part(0,-1,1),part(0,1,-1),part(1,-1,-1))
    e=column(w,0)
    b=e+[-v for v in e]
    q=[x+y for x,y in zip(e,T[0],strict=True)]+[-v for v in T[0]]
    D=edge(A,b,q)
    assert len(D)==4*m+1 and all(-1<=x<=1 for row in D for x in row)
    return D

def export(write):
    for name,A,i in [('binary',bin_matrix(5),257),('ternary',int_matrix(6),257)]:
        path=Path(__file__).resolve().parent/(name+'.txt')
        s='\n'.join(' '.join(map(str,r)) for r in A)+'\n'
        if write:
            path.write_bytes(s.encode())
        assert path.read_bytes()==s.encode()
        print(name,len(A),"diagonal index, one-based",i)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    export(parser.parse_args().write)
