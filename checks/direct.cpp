// Direct modular check from the matrix and claimed entry. C++17.
// No generator code or external arithmetic libraries are used.
#include <cassert>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include <algorithm>
#include <cstdint>
#ifdef NDEBUG
#error Compile with assertions
#endif
using namespace std;
using Z=int64_t;
using Matrix=vector<vector<Z>>;
Z mod(Z x,Z p){x%=p;return x<0?x+p:x;}
Z power(Z a,Z k,Z p){Z r=1;for(;k;a=a*a%p,k>>=1)if(k&1)r=r*a%p;return r;}
bool prime(Z p){for(Z i=2;i*i<=p;i++)if(p%i==0)return false;return p>=2;}
Z readmod(const string& s,Z p){
    Z x=0;for(size_t k=s[0]=='-';k<s.size();++k){
        int y=s[k]-'0';assert(0<=y&&y<10);x=(10*x+y)%p;
    }
    return s[0]=='-' ?mod(-x,p):x;
}
Z det(Matrix A,Z p){
    const int n=A.size();
    Z result=1;
    for(auto&r:A)for(auto&x:r)x=mod(x,p);
    for(int j=0;j<n;++j){
        int i=j;while(i<n&&A[i][j]==0)++i;
        if(i==n)return 0;
        if(i!=j){swap(A[i],A[j]);result=mod(-result,p);}
        Z a=A[j][j];result=result*a%p;
        Z b=power(a,p-2,p);
        for(int h=j+1;h<n;++h){
            if(!A[h][j])continue;
            Z f=(A[h][j]*b)%p;
            for(int t=j+1;t<n;++t)A[h][t]=mod(A[h][t]-f*A[j][t],p);
        }
    }
    return result;
}
void verify(string file,int R,bool binary){
    ifstream a("examples/"+file+".txt"),b("examples/"+file+".meta");
    int n,i,j;
    Z determinant,den;string num,ex;
    assert(b>>n>>determinant>>i>>j>>num>>den);assert(!(b>>ex));
    assert(1<=i&&i<=n&&1<=j&&j<=n&&den==abs(determinant)&&den>0&&den<1000);
    Matrix A(n,vector<Z>(n));
    for(auto&row:A)for(auto&x:row){assert(a>>x);assert(abs(x)<=R&&(!binary||x>=0));}
    assert(!(a>>ex));
    --i;--j;
    Matrix B=A;B.erase(B.begin()+j);
    for(auto&row:B)row.erase(row.begin()+i);
    // |det| and |cofactor| <= (R*n)^n. A decimal string of length
    // t is less than 2^(4t). Product of s primes exceeds 2^(29s).
    int bits=0;
    while((1LL<<bits)<R*n)++bits;
    int goal=max(bits*n,4*int(num.size()))+1;
    Z p=1000000007;int count=0;
    for(;29*count<goal;++count){
        while(!prime(p))--p;
        assert(p>(1LL<<29)&&p<(1LL<<30));
        assert(det(A,p)==mod(determinant,p));
        Z cofactor=det(B,p);
        if((i+j)%2)cofactor=mod(-cofactor,p);
        Z target=mod((determinant/den)*readmod(num,p),p);
        assert(cofactor==target);--p;
    }
    cout<<file<<" verified. determinant "<<determinant<<", inverse ("<<i+1<<","<<j+1
        <<"), "<<count<<" primes, product over 2^"<<29*count<<endl;
}
int main(){
    verify("binary139",1,true);verify("binary274",1,true);
    verify("integer163-1",1,false);verify("integer163-41",41,false);
}
