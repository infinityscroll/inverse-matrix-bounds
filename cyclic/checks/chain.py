"""Exact checks of cyclic primitive sign extensions. No floating point
is used in the proof checks. Python 3.10+, standard library only.
"""
from math import gcd

if not __debug__:
    raise RuntimeError("Enable assertions.")


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def add(a, b, coeff=1):
    return [[x+coeff*y for x,y in zip(u,v,strict=True)] for u,v in zip(a,b,strict=True)]


def block(a,b,c,d):
    return [u+v for u,v in zip(a+c,b+d,strict=True)]


def scale(c,a):
    return [[x*c for x in u] for u in a]


def transpose(a):
    return [list(v) for v in zip(*a,strict=True)]


def dot(u,v):
    return sum(x*y for x,y in zip(u,v,strict=True))


def matmul(a,b):
    bt=transpose(b)
    return [[dot(u,v) for v in bt] for u in a]


def diag(a,b):
    z=[[0]*len(b) for _ in a]
    return block(a,z,transpose(z),b)


def walsh(n):
    h=[[1]]
    while len(h)<n:
        h=block(h,h,h,scale(-1,h))
    assert len(h)==n
    return h


def skew(d):
    assert d%2==0
    Q=[[int(j>i)-int(i>j) for j in range(d)] for i in range(d)]
    I=[[(-1)**(i+j)*Q[i][j] for j in range(d)] for i in range(d)]
    u=[(-1)**i for i in range(d)]
    W=[[x]*d for x in u]
    assert matmul(Q,I)==eye(d)
    assert matmul(matmul(Q,W),I)==scale(-1,transpose(W))
    assert matmul(W,W)==scale(0,eye(d))
    return Q,I,W,transpose(W)


def sign_poly(u,v,d):
    """A Golay pair gives a width-two matrix polynomial.
    Tensor on the right with Walsh to raise the width."""
    assert len(u)==len(v)
    w=walsh(d//2)
    return [block(scale(x,w),scale(y,w),scale(-t,w),scale(s,w))
            for x,y,t,s in zip(u,v,reversed(v),reversed(u),strict=True)]


def golay(a):
    if a<1:
        raise ValueError("positive length expected")
    if a%2==0 and a!=10:
        u,v=golay(a//2)
        return u+v,u+[-t for t in v]
    if a==1:
        return [1],[1]
    if a==10:
        return [1,1,-1,1,-1,1,-1,-1,1,1],[1,1,-1,1,1,1,1,1,-1,-1]
    raise ValueError("No stored Golay pair of length "+str(a))


def poly_check(H):
    a,d=len(H),len(H[0])
    for h in H:
        assert len(h)==d and all(len(u)==d for u in h)
        assert all(abs(x)==1 for r in h for x in r)
    for k in range(a):
        z=scale(0,eye(d))
        for i in range(a-k):
            z=add(z,matmul(transpose(H[i]),H[i+k]))
        assert z==scale((d*a if k==0 else 0),eye(d)),(k,z)


def cyclic(H, mode='primitive'):
    """Construct sign extension as N-by-N arrays of d-by-d blocks.
    U is the two-block Walsh transform, S shifts a vector forward.
    """
    poly_check(H)
    a,d=len(H),len(H[0])
    N=2*(a+1)
    l=N*d
    q,qi,w,wt=skew(d)
    assert [u[0] for u in q]==[0]+[-1]*(d-1)
    C=[[0]*(2*l+1) for _ in range(2*l)]
    for t in range(N):
        for i in range(d):
            u=t*d+i
            if mode=='chain':
                beta=q[i][0] if t==0 else 0
            elif mode in ('primitive','control'):
                beta=(-1)**i if t%2 else -1
                if mode=='primitive' and t==0:
                    beta-=2*q[i][0]
            else:
                raise ValueError('mode')
            C[u][-1]=beta
            C[u+l][-1]=-beta
            for k in range(N):
                for j in range(d):
                    v=k*d+j
                    z=(t-k)%N
                    if z==0:
                        first=int(i==((j+int(t==0))%d))
                        last=(qi if t%2 else q)[i][(j+int(t==0))%d]
                        b=tuple(x*(-1 if t==0 else 1) for x in (first+last,first-last,first-last,first+last))
                    elif z==N-1:
                        x=(wt if k%2 else w)[i][j]
                        b=(x,-x,-x,x)
                    elif z<=a:
                        x=H[z-1][(i-int(t==0))%d][j]*(-1 if t==0 else 1)
                        b=(x,-x,x,-x)
                    else:
                        x=H[N-z-2][j][i]
                        b=(x,x,-x,-x)
                    C[u][v],C[u][l+v],C[l+u][v],C[l+u][l+v]=b
    assert all(abs(x)==1 for row in C for x in row[:-1])
    return C


def normalized(C):
    return [[1]*len(C[0])]+[
        [(1-t*u)//2 for t,u in zip(row,C[0],strict=True)] for row in C[1:]
    ]


def relation(B):
    """All signed maximal minors of [A|b], via fraction-free elimination.
    The last coordinate is det A. The other coordinates follow by exact
    back substitution for A x = -b det A.
    """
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


def det(B):
    """Determinant of a nonsingular matrix, calculated independently."""
    a=[row[:] for row in B]
    n=len(a)
    prev=sgn=1
    for k in range(n-1):
        j=next((i for i in range(k,n) if a[i][k]),None)
        if j is None:
            return 0
        if j!=k:
            a[j],a[k]=a[k],a[j]
            sgn=-sgn
        p=a[k][k]
        for u in a[k+1:]:
            for j in range(k+1,n):
                u[j],rem=divmod(u[j]*p-u[k]*a[k][j],prev)
                assert not rem
        prev=p
    return sgn*a[-1][-1]


def border(H):
    """Return a binary matrix with absolute determinant four.
    Check the boundary and compute a designated cofactor.
    """
    C=cyclic(H,'chain')
    h=len(C)
    l=h//2
    d=len(H[0])
    v=[int(i==d-1)-int(i==l+d-1) for i in range(h)]
    z=[r[-1] for r in C]
    # (J-H)/2 together with the constant pivot 2. Selector and
    # right column are signed. First expand the pivot with negative
    # copies of its own variable and of the column variable.
    # Original block variables are X, t, y. Extra ones are yn=-y,
    # yp=y, tn=-t, and z=-X_low.
    A=[]
    for r,coef in zip(C,z,strict=True):
        A.append([(1-x)//2 for x in r[:-1]]+
                 [int(coef==1),1,0,0,int(coef==-1),0])
    A.append([1]*h+[0,1,0,1,0,0])
    A.append([int(y==1) for y in v]+[0,0,0,0,0,1])
    A.append([0]*h+[0,1,1,0,0,0])
    A.append([0]*h+[0,0,1,1,0,0])
    A.append([0]*h+[1,0,0,0,1,0])
    A.append([int(y==-1) for y in v]+[0,0,0,0,0,1])
    return A,h+1,h


def check(H,control=False,br=True):
    d,a=len(H[0]),len(H)
    h=4*d*(a+1)
    D=a*d
    Z=D**(h//2)-1
    C=cyclic(H,'control' if control else 'primitive')
    A=normalized(C)
    assert all(abs(r[-1])==1 for r in C)
    assert A[0]==[1]*(h+1)
    assert all(len(row)==h+1 and set(row)<={0,1} for row in A)
    c=relation(A)
    assert abs(c[-1])==2*Z
    assert sum(c)==0
    assert all(v%2==1 for v in c[:-1])
    # Undo column normalization, then recover the paired inverse vector.
    s=[m*t for m,t in zip(c,C[0],strict=True)]
    F=Z//(D-1)-(0 if control else 2)
    assert abs(s[d-1]-s[h//2+d-1])==2*F
    if control:
        assert gcd(*c)>1
        print("omitted correction",a,d,h,gcd(*c),flush=True)
        return
    assert gcd(F,Z)==1==gcd(*c)
    if br:
        B,i,j=border(H)
        assert all(len(v)==h+6 and set(v)<={0,1} for v in B)
        assert abs(det(B))==4
        minor=[r[:j]+r[j+1:] for k,r in enumerate(B) if k!=i]
        assert abs(det(minor))==2*Z
    print(a,d,h,Z.bit_length(),gcd(*c),"yes" if br else "skip",flush=True)
    return A,c


def main():
    print("a d h bits-Z gcd det-and-cofactor")
    for a,d in [(1,2),(2,2),(4,2),(8,2),(10,2),(16,2),(20,2),(32,2),
                (1,4),(2,4),(4,4),(8,4),(1,8),(2,8),(4,8),(1,16)]:
        check(sign_poly(*golay(a),d))
    check(sign_poly(*golay(2),2),True)


if __name__=='__main__':
    main()
