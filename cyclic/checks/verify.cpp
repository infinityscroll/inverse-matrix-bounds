// Integer validation independent of the generator, using modular LU.
// Compile with an ordinary C++17 compiler. All modular arithmetic fits
// in signed 64 bits. No code for generating the matrices is imported.
#include <algorithm>
#include <cmath>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Int = long long;
using Matrix = std::vector<std::vector<Int>>;

void require(bool ok, const char* msg) {
    if(!ok) throw std::runtime_error(msg);
}

bool prime(Int p) {
    if(p<=1) return false;
    for(Int i=2; i*i<=p; ++i)
        if(p%i==0) return false;
    return true;
}

Int power(Int x, Int e, Int p) {
    Int v=1;
    for(;e;e>>=1,x=x*x%p) if(e&1) v=v*x%p;
    return v;
}

Int residue(const std::string& value,Int p) {
    Int x=0;
    for(char c:value) x=(x*10+(c-'0'))%p;
    return x;
}

Int det(Matrix a, Int p) {
    const int n=int(a.size());
    Int z=1;
    for(auto& row:a) for(Int& x:row) x=(x+p)%p;
    for(int i=0;i<n;i++) {
        int k=i;
        while(k<n&&!a[k][i]) ++k;
        if(k==n) return 0;
        if(k!=i){ std::swap(a[k],a[i]); z=(p-z)%p; }
        const Int v=a[i][i];
        z=z*v%p;
        Int inv=power(v,p-2,p);
        for(int t=i+1;t<n;t++) {
            const Int u=a[t][i]*inv%p;
            if(u==0)continue;
            for(int j=i+1;j<n;j++)
                a[t][j]=(a[t][j]+(p-u)*a[i][j])%p;
        }
    }
    return z;
}

void test(const std::string& dir,const std::string& name,int n,int r,int c) {
    std::ifstream file(dir+"/"+name+".txt");
    Matrix a(n,std::vector<Int>(n));
    for(auto& row:a)for(Int& x:row){
        require(bool(file>>x),"matrix too short");
        require(x<=1&&x>=(name=="ternary"?-1:0),"alphabet");
    }
    std::string extra;
    require(!(file>>extra),"matrix too long");
    auto b=a;
    b.erase(b.begin()+r-1);
    for(auto& row:b)row.erase(row.begin()+c-1);
    // Each prime > 2^29. Hadamard gives |det| <= n^(n/2) <= 2^(9n/2)
    // for these four sizes. A claimed value has at most 4.5n+1 bits.
    // Ensure product > twice the larger magnitude. Use one sign per
    // determinant, common to ALL the primes.
    int count=0;
    bool pos=true,neg=true,posb=true,negb=true;
    for(Int p=1000000007LL;29*count<=5*n+3;p-=2) {
        if(!prime(p))continue;
        require(p>(1LL<<29),"small modulus");
        ++count;
        Int d=det(a,p);
        Int f=det(b,p);
        Int D=0,F=0;
        if(name=="binary") {
            D=4; F=2*(power(2,792,p)+p-1)%p;
        } else if(name=="ternary") {
            D=1; F=(power(2,1056,p)+p-1)%p;
        } else if(name=="open") {
            D=1;
            F=residue("161548263902114938557504281082837669845922531901460023203084523599380142977099988783248483275472629976187745215716665074",p);
        } else {
            D=residue("123456789012345678901234567890",p);
            F=2*(power(20,44,p)+p-1)%p;
        }
        pos&=(d==D);neg&=((d+D)%p==0);
        posb&=(f==F);negb&=((f+F)%p==0);
        require(pos||neg,"determinant mismatch");
        require(posb||negb,"minor mismatch");
    }
    require(name!="prescribed"||pos,"wrong signed target");
    if(name=="open")require(pos!=posb,"wrong cofactor sign for odd row plus column");
    std::cout<<name<<" order "<<n<<" "<<count<<" primes, product > 2^"<<29*count
             <<", det sign "<<(pos?"+":"-")<<", minor sign "<<(posb?"+":"-")<<std::endl;
}

int main(int argc,char** argv) {
    const std::string dir=argc>1?argv[1]:"examples";
    test(dir,"prescribed",109,109,89);
    test(dir,"binary",270,266,265);
    test(dir,"ternary",265,265,265);
    test(dir,"open",248,2,59);
}
