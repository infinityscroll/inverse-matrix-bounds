// Enumerate atoms over the ternary 4-cube by inverse pair contraction.
#ifdef NDEBUG
#error Compile with assertions enabled.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;

using Vec = array<int,4>;
using Word = string;          // Bytes in [0,80]. Zero bytes are valid.
using Pair = pair<int,int>;
using Support = vector<Pair>; // Multiplicity followed by vector index.
using Action = array<char,81>;
constexpr int zero = 40;
Vec V[81];
int weight[81], priority_key[81][81];
vector<Pair> splits[81];
vector<Action> signs[24];
Vec permutations[24];

int pack(const Vec& x) {
    int z = zero, place = 1;
    for (int d : x) {
        if (abs(d) > 1) return -1;
        z += d * place;
        place *= 3;
    }
    return z;
}

Vec plus_vec(Vec x, const Vec& y) {
    for (int i = 0; i < 4; ++i) x[i] += y[i];
    return x;
}

void initialize() {
    for (int i = 0; i < 81; ++i) {
        int k = i;
        for (int& u : V[i]) {
            u = k % 3 - 1;
            k /= 3;
            weight[i] += abs(u);
        }
        assert(pack(V[i]) == i);
    }
    Vec p = {0,1,2,3};
    int t = 0;
    do {
        permutations[t] = p;
        for (int m = 0; m < 16; ++m) {
            Action g;
            for (int i = 0; i < 81; ++i) {
                Vec y;
                for (int j = 0; j < 4; ++j)
                    y[j] = V[i][p[j]] * ((m >> j & 1) ? -1 : 1);
                g[i] = char(pack(y));
            }
            signs[t].push_back(g);
        }
        ++t;
    } while (next_permutation(p.begin(),p.end()));
    assert(t == 24);
    for (int a = 0; a < 81; ++a) for (int b = 0; b < 81; ++b) {
        int z = pack(plus_vec(V[a],V[b]));
        int x = min(weight[a],weight[b]), y = max(weight[a],weight[b]);
        priority_key[a][b] = z < 0 ? 1000 : 25*weight[z] + 5*x + y;
        if (z >= 0 && z != zero && a != zero && b != zero && a < b)
            splits[z].emplace_back(a,b);
    }
}

// Canonicalize by first sorting the four coordinate weights, then taking
// the lexicographically least sorted word over all compatible actions.
Word canonical(const Word& w) {
    Vec counts{};
    for (int x : w)
        for (int j = 0; j < 4; ++j) counts[j] += abs(V[x][j]);
    Vec sorted = counts;
    sort(sorted.begin(),sorted.end());
    Word current = w, best;
    for (int i = 0; i < 24; ++i) {
        bool valid = true;
        for (int j = 0; j < 4; ++j)
            if (counts[permutations[i][j]] != sorted[j]) valid = false;
        if (!valid) continue;
        for (const auto& g : signs[i]) {
            for (size_t j = 0; j < w.size(); ++j) current[j] = g[int(w[j])];
            sort(current.begin(),current.end());
            if (best.empty() || current < best) best = current;
        }
    }
    assert(!best.empty());
    return best;
}

struct Subsets {
    int size = 0, index[32], copies[32];
    Vec lower[33], upper[33];

    void setup(const Support& support, int z) {
        size = 0;
        for (auto [m,x] : support) if (m > (x==z)) {
            index[size] = x;
            copies[size++] = m - (x==z);
        }
        lower[size] = upper[size] = Vec{};
        for (int i = size-1; i >= 0; --i) {
            lower[i] = lower[i+1];
            upper[i] = upper[i+1];
            for (int j = 0; j < 4; ++j) {
                int v = copies[i] * V[index[i]][j];
                lower[i][j] += min(v,0);
                upper[i][j] += max(v,0);
            }
        }
    }

    bool has(int i, Vec target) const {
        if (target == Vec{}) return true;
        if (i == size) return false;
        const Vec& v = V[index[i]];
        int a = 0, b = copies[i];
        for (int j = 0; j < 4; ++j) {
            int x = target[j] - upper[i+1][j];
            int y = target[j] - lower[i+1][j];
            if (v[j] < 0) { a = max(a,-y); b = min(b,-x); }
            else if (v[j] > 0) { a = max(a,x); b = min(b,y); }
            else if (x > 0 || y < 0) return false;
            if (a > b) return false;
        }
        for (int j = 0; j < 4; ++j) target[j] -= a*v[j];
        for (int k = a; k <= b; ++k) {
            if (has(i+1,target)) return true;
            for (int j = 0; j < 4; ++j) target[j] -= v[j];
        }
        return false;
    }
};

int main(int argc, char** argv) {
    assert(argc==2);
    initialize();
    ifstream f(argv[1]);
    assert(f.good());
    unordered_set<Word> level[32];
    int n, seeds = 0;
    while (f >> n) {
        assert(2<=n && n<=25);
        Word w;
        Vec u{};
        for (int i = 0; i < n; ++i) {
            int a;
            if (!(f >> a)) return 2;
            assert(0<=a && a<=80 && a!=zero);
            w += char(a);
            u = plus_vec(u,V[a]);
        }
        assert(u == Vec{});
        level[n].insert(canonical(w));
        ++seeds;
    }
    assert(f.eof() && !f.bad() && seeds==163);
    int total=0, max_unit=0, max_support=0;
    for (n=2; n<=30; ++n) {
        long long checked=0, kept=0;
        map<int,int> support_sizes;
        vector<Word> top;
        total += int(level[n].size());
        for (const Word& w : level[n]) {
            Support support;
            for (int a : w) {
                if (support.empty() || support.back().second != a)
                    support.emplace_back(1,a);
                else ++support.back().first;
            }
            ++support_sizes[int(support.size())];
            sort(support.begin(),support.end());
            max_support = max(max_support,int(support.size()));
            if (support.front().first==1) max_unit = n;
            if (n>=28) top.push_back(w);
            for (auto [t,z] : support) {
                int cap=1000;
                for (auto [m,x] : support) if (x!=z || m>1)
                for (auto [k,y] : support) if (x<y && (y!=z || k>1))
                    cap = min(cap,priority_key[x][y]);
                Subsets test;
                for (auto [a,b] : splits[z]) {
                    int v = priority_key[a][b];
                    if (v>cap) continue;
                    bool minimal_pair = true;
                    for (auto [m,x] : support) if (x!=z || m>1)
                        if (priority_key[a][x]<v || priority_key[b][x]<v) {
                            minimal_pair=false;
                            break;
                        }
                    if (!minimal_pair) continue;
                    ++checked;
                    if (!test.size) test.setup(support,z);
                    if (test.has(0,V[80-a])) continue;
                    ++kept;
                    Word child = w;
                    auto j = child.find(char(z));
                    assert(j != Word::npos);
                    child[j] = char(a);
                    child += char(b);
                    level[n+1].insert(canonical(child));
                }
            }
        }
        cout<<"length "<<n<<" orbits "<<level[n].size()
            <<" checked "<<checked<<" retained "<<kept<<" supports";
        for (auto [s,k] : support_sizes) cout<<" "<<s<<":"<<k;
        cout<<"\n";
        sort(top.begin(),top.end());
        for (const Word& w : top) {
            cout<<"representative "<<n;
            for (int a : w) cout<<" "<<a;
            cout<<"\n";
        }
        level[n].clear();
    }
    cout<<"length 31 orbits "<<level[31].size()<<"\n";
    cout<<"nonzero alphabet, total orbits "<<total<<" largest support "<<max_support
        <<" longest with multiplicity one "<<max_unit<<"\n";
    assert(level[31].empty() && max_support==12);
}
