"""Exact checks of the variable-radius unimodular construction."""
from verify_shear import (Path, mulv, addv, vec, nz, eye, add, scale, dot, transpose,
                         det, matmul, block, diag, golay, sign_poly, cyc, log2, prod,
                         Random, insert, full, walsh)


def pell(radius):
    x,y=1,0
    while 41*x+58*y<=radius:
        x,y=17*x+24*y,12*x+17*y
    assert x%4==1 and y%4==0 and x*x-2*y*y==1
    assert x+2*y<=radius<99*x
    return x,y


def place(first,l):
    z=[None]*l
    for i,j in enumerate((0,l-1,l//4,l//4-1,3*l//4,3*l//4-1)):
        z[j]=first+i
    it=iter(range(first+6,first+l))
    return [j if j is not None else next(it) for j in z]


def transfer(A,idx,mid):
    axes=[i for i,v in enumerate(mid) if not v]
    future=max(idx)+1
    # Two equal future restrictions give a ternary selector by subtraction.
    # Test the small example by pairs first.
    seen={}
    best=0
    z=None
    for a in axes:
        for b in range(-1,a):
            if b>=0 and b not in axes:continue
            val=tuple(u+(v if b>=0 else 0) for u,v in zip(A[a][future:],A[b][future:],strict=True))
            if val not in seen:
                seen[val]=[a]+([b] if b>=0 else [])
                continue
            r=[0]*len(A)
            for i in [a]+([b] if b>=0 else []):r[i]+=1
            for i in seen[val]:r[i]-=1
            y=vec(transpose(A),r)
            assert not any(y[future:])
            strength=sum(abs(y[j]) for j in idx[1:-1])
            if strength>best:
                best=strength
                z=r
    if z is None:raise ValueError("no witness by pairs")
    return z


def group_response(f,idx,z,B,Z):
    w=len(f)
    ve=[0]*w
    l=len(idx)
    for j,a in enumerate(idx):
        ve[a]=z[a]*sum((B**2)**q*f[idx[(j+q)%l]]*z[idx[(j+q)%l]]*(
              1 if j+q<l else -1) for q in range(l))
    vo=[(y-Z*x)//B for x,y in zip(f,ve,strict=True)]
    assert addv(ve,vo,-B)==mulv(Z,f)
    return ve,vo


def build_integer(C,sizes,r,write=False):
    x,y=pell(r)
    A=cyc(C)
    m,w,d=len(C)+1,len(A),len(C[0])
    k=len(sizes)
    n=4*w+k
    D=w-d
    assert d%8==0 and sum(sizes)==m
    assert matmul(transpose(A),A)==scale(D,eye(w))
    P=[[0]*w for _ in range(w)]
    B=4*r*r*D
    groups=[place(sum(sizes[:i])*d,b*d) for i,b in enumerate(sizes)]
    odds=[[r*(q[idx[0]]-q[idx[-1]])//2 for q in A] for idx in groups]
    rows=[transfer(A,idx,odds[i+1]) for i,idx in enumerate(groups[:-1])]
    gs,ps,Zs,ss=[],[],[],[]
    for i,idx in enumerate(groups):
        l=len(idx)
        fpos,lpos=idx[0],idx[-1]
        z=[0]*w
        a=[0]*w
        a[fpos]=1
        z[fpos]=z[lpos]=1
        if i<k-1:
            vals=vec(transpose(A),rows[i])
            b=nz(vals[fpos]+vals[lpos])
            for j in idx[1:-1]:z[j]=b*nz(vals[j])
        else:
            for j in idx[1:-1]:z[j]=(-1)**j
        for h,j in enumerate(idx):
            t=idx[(h+1)%l]
            P[j][t]=z[j]*z[t]*(1 if h+1<l else -1)
        H=[[0]*w for _ in range(w)]
        for h,j in enumerate(idx):
            for q,tau in [(1,1),(3,-1)]:
                s=h+q*l//4
                t=idx[s%l]
                H[j][t]=tau*z[j]*z[t]*(1 if s<l else -1)
        f=addv(mulv(x,z),vec(H,z),y)
        assert all(f[j]==z[j]*(x+2*y*int(l//4<=h<3*l//4)) for h,j in enumerate(idx))
        assert addv(mulv(x,f),vec(H,f),-y)==z
        Z=1+B**(2*l)
        ve,vo=group_response(f,idx,z,B,Z)
        assert vo==mulv(B,vec(P,ve))
        ye=mulv(-2*r,vec(A,ve))
        yo=mulv(-2*r,vec(A,vo))
        ps.append(addv(ye+yo,ve+vo)+addv(ye+yo,ve+vo,-1))
        Zs.append(Z)
        gs.append(f+[0]*w+mulv(-1,f)+[0]*w)
        two=a[:]
        two[lpos]=1
        corr=addv(mulv(x-1,two),vec(transpose(H),two),-y)
        assert not any(t%4 for t in corr)
        even=addv(mulv(r,A[fpos]),[t//4 for t in corr])
        ss.append(addv(a,even)+odds[i]+mulv(-1,even)+odds[i])
    assert matmul(transpose(P),P)==eye(w)
    zero=[[0]*w for _ in range(w)]
    T=diag(A,A)
    V=block(zero,transpose(A),matmul(P,transpose(A)),zero)
    Plus=scale(r,add(T,V))
    Diff=scale(r,add(T,V,-1))
    Core=block(add(eye(2*w),Plus),scale(-1,Diff),Diff,add(eye(2*w),Plus,-1))
    assert all(max(map(abs,v))<=r for v in Core)
    assert all(vec(Core,p)==mulv(Z,g) for p,Z,g in zip(ps,Zs,gs,strict=True))
    assert matmul(ss,transpose(ps))==eye(k)
    L=[]
    for i,s in enumerate(ss):
        trans=[0]*w+(mulv(r,rows[i-1]) if i else [0]*w)
        L.append(addv(s,trans+trans))
    sch=matmul(L,transpose(ps))
    assert all(sch[i][j]==int(i==j) for i in range(k) for j in range(i,k))
    assert all(sch[i+1][i] for i in range(k-1))
    alphas=[]
    current=[0]*(4*w)
    for i in range(k):
        rhs=int(i==0)+dot(L[i],current)
        assert rhs
        options=[(-rhs,1),(rhs,-1)]
        a,b=max(options,key=lambda ab:abs(dot(L[i+1],addv(current,ps[i],ab[0]))) if i+1<k else 0)
        alphas.append(a)
        current=addv(current,ps[i],a)
        L[i]=addv(L[i],ss[i],b-1)
    t=[a*Z for a,Z in zip(alphas,Zs,strict=True)]
    inverse=mulv(-1,current)+t
    N=block(Core,transpose(gs),L,[[0]*k for _ in range(k)])
    assert all(max(map(abs,v))<=r for v in N)
    assert vec(N,inverse)==[0]*(4*w)+[1]+[0]*(k-1)
    determinant=det(N)
    assert abs(determinant)==1
    loss=(n-1)*(.5*log2(n-1)+log2(r))-log2(abs(t[-1]))
    print(f"n={n} r={r} Pell=({x},{y}) sizes={sizes} determinant={determinant} "
          f"entry[{n},{4*w+1}] digits={len(str(abs(t[-1])))} loss_bits={loss:.3f}",flush=True)
    if write:
        name=f"integer{n}-{r}"
        Path(name+".txt").write_text("".join(" ".join(map(str,row))+"\n" for row in N))
        Path(name+".meta").write_text(f"{n} {determinant} {n} {4*w+1} {t[-1]} 1\n")
    return N


if __name__=="__main__":
    if not __debug__:raise RuntimeError("assertions required")
    for a,sizes,rs in [(1,[2],[1,41]),(2,[2,1],[1,41,1024]),(4,[3,1,1],[1,41])]:
        C=sign_poly(*golay(a),8)
        for r in rs:
            build_integer(C,sizes,r,write=a==4)
    one=[walsh(2)]
    build_integer(full(insert(one,one)),[3,1],1400)
