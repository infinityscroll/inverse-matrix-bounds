"""Create explicit threshold gates from certified inverse rows."""
from verify_rows import Path, solve, nz
import json


def gate(n):
    stem=f'dense{n}'
    A=[list(map(int,r.split())) for r in Path(stem+'.txt').read_text().splitlines()]
    order,det,j,numer,den,*row=map(int,Path(stem+'.meta').read_text().split())
    assert n==order and 1<=j<=n and len(row)==n
    # First row (1,...,1,-1); other rows (1-2A_i,-1).
    # r*S=(2*den)*e_j, labels align with r.
    S=[[1]*n+[-1]]+[[1-2*t for t in v]+[-1] for v in A]
    cert=[sum(row)]+[-x for x in row]
    labels=[nz(x) for x in cert]
    _,solution=solve(S,labels)
    assert all((t*2*den).denominator==1 for t in solution)
    # Doubling integral weights and perturbing the threshold by one
    # guarantees odd values on every vertex.
    integral=[int(t*4*den) for t in solution]
    integral[-1]+=1
    lower=(sum(map(abs,cert))+2*den-1)//(2*den)
    doc=dict(arity=n,encoding="Sign inputs in {-1,1}^n. Output is the sign of weights dot input minus threshold.",
             coordinate=j,minimum_coordinate=lower,weights=integral[:-1],threshold=integral[-1],
             denominator=2*den,dual=cert,vertices=['1'*n]+[''.join(str(1-x) for x in r) for r in A])
    Path(f'gate{n}.json').write_text(json.dumps(doc,indent=2)+"\n")
    print('n',n,'lower bound',lower,'digits',len(str(lower)),flush=True)


if __name__=='__main__':
    if not __debug__:raise RuntimeError("assertions required")
    for n in [178,179,194]:gate(n)
