"""Write or validate the three plain-text square matrix examples."""
import argparse
from pathlib import Path
from chain import golay, sign_poly, border
from box import box
from prescribe import Family

BASE=Path(__file__).resolve().parent.parent/'examples'


def export(write=False):
    P=sign_poly(*golay(32),2)
    B,i,j=border(P)
    t=123456789012345678901234567890
    n=265
    F=Family(sign_poly(*golay(10),2))
    for name,A,r,c,m,cf in [
        ('binary',B,i,j,4,2*((1<<792)-1)),
        ('ternary',box(P,1),n-1,n-1,1,(1<<1056)-1),
        ('prescribed',F.encode(t),F.order-1,F.h,t,F.rad),
    ]:
        s='\n'.join(' '.join(map(str,row)) for row in A)+'\n'
        path=BASE/(name+'.txt')
        if write:
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(s.encode())
        assert path.read_bytes()==s.encode()
        print(name,len(A),"delete",r+1,c+1,"abs-det",m,"abs-minor-bits",cf.bit_length())


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='write the three files before verifying')
    export(parser.parse_args().write)
