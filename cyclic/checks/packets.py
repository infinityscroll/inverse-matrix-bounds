"""Small packets built by the two operations in Kolpakov, Lemma 4.
This file checks the use of the polynomial identity at non-Golay lengths.
It need not optimize width, and it does not implement the analytic theorem.
"""
from chain import eye, walsh, matmul, add, scale, transpose, poly_check, block, diag
from chain import check as sign_check
from box import check as box_check


def tensor(A,B):
    return [[x*y for x in u for y in v] for u in A for v in B]


def coloring(k):
    return [0]*(k//2)+[1]*(k//2)


def sort_both(A,l):
    p=sorted(range(len(l)),key=lambda i:l[i])
    return [[[v[i][j] for j in p] for i in p] for v in A]


def check(P):
    a,d=len(P),len(P[0])
    assert d>=2 and d&(d-1)==0
    for H in P:
        assert len(H)==d
        for B in [H,transpose(H)]:
            for u in B:
                assert len(u)==d
                assert set(u)<={0,1,-1}
                assert sum(map(abs,u[:d//2]))==sum(map(abs,u[d//2:]))==1
    for k in range(a):
        M=scale(0,eye(d))
        for i in range(a-k):
            M=add(M,matmul(transpose(P[i]),P[i+k]))
        assert M==scale(0 if k else 2*a,eye(d))
    return P


def up(P,d):
    k=len(P[0])
    assert k<=d
    while k<d:
        P=sort_both([diag(H,H) for H in P],coloring(k)*2)
        k*=2
    assert k==d
    return P


def restrict(A,c):
    return [[x if t==c else 0 for t,x in zip(coloring(len(A)),u,strict=True)]
            for u in A]


def double_product(P,Q):
    n=max(len(P[0]),len(Q[0]))
    A,B=up(P,n),up(Q,n)
    return [matmul(restrict(H,c),K) for H in A for c in (0,1) for K in B]


def insert(P,Q):
    # Put P on the two ends and Q in the middle.
    a,b,k,l=len(P),len(Q),len(P[0]),len(Q[0])
    C=up([walsh(2)],k)[0]
    ends=[[tensor(matmul(restrict(C,c),H),eye(l)) for H in P] for c in (0,1)]
    middle=[tensor(eye(k),H) for H in Q]
    z=scale(0,eye(k*l))
    A=ends[0]+[z]*b+ends[1]
    B=[z]*a+middle+[z]*a
    new=[block(u,v,scale(-1,transpose(y)),transpose(x))
         for u,v,x,y in zip(A,B,reversed(A),reversed(B),strict=True)]
    labels=[i^j for i in coloring(k) for j in coloring(l)]*2
    return sort_both(new,labels)


def full(P):
    check(P)
    K=walsh(len(P[0])//2)
    A=[matmul(H,diag(K,K)) for H in P]
    poly_check(A)
    return A


def main():
    P=check([walsh(2)])
    two=check(double_product(P,P))
    A={1:P,2:two,3:insert(P,P),5:insert(two,P)}
    A[6]=double_product(A[3],P)
    A[9]=insert(double_product(two,P),P)
    A[10]=double_product(P,A[5])
    A[12]=double_product(A[3],two)
    A[18]=double_product(A[3],A[3])
    A[7]=insert(A[3],P)
    print("Verified packets (length, width) and full-sign Gram identities")
    for j in sorted(A):
        T=full(A[j])
        assert len(T)==j
        print(j,len(T[0]),flush=True)
    print("Order 128 and 192 sign cores and the two binary borders")
    for j in [3,5]:
        sign_check(full(A[j]))
    print("Order 129 integer border")
    box_check(full(A[3]),1)


if __name__=="__main__":
    main()
