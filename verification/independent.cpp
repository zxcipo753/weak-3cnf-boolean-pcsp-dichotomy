// C++17. All masks are literal truth tables. This verification does not call the SAT solver.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <utility>
#include <vector>

using Pair = std::pair<int,int>;
using Tables = std::bitset<256>;
using Point = std::array<int,3>;

std::array<std::array<int,256>,256> image3{};
std::array<int,256> image5{};
std::array<std::array<Tables,8>,256> allows{};
std::array<std::array<int,8>,6> rearrange{};

int digit(int v, int j) { return (v >> j) & 1; }
int at(int f,int x,int y,int z) {
    int result = 0;
    for (int j=0; j<3; ++j) {
        int address = digit(x,j) + 2*digit(y,j) + 4*digit(z,j);
        result |= digit(f,address) << j;
    }
    return result;
}
std::vector<int> rows(int r) {
    std::vector<int> out;
    for (int x=0; x<8; ++x) if (digit(r,x)) out.push_back(x);
    return out;
}
Pair orbit(int r,int b) {
    Pair best{256,8};
    for (auto map : rearrange) {
        int s=0;
        for (int x : rows(r)) s |= 1 << map[x];
        best=std::min(best,Pair{s,map[b]});
    }
    return best;
}
int flipped(int r,int b) {
    int s=0;
    for (int x : rows(r)) s |= 1 << (x^b);
    return s;
}
int dual(int f) {
    int g=0;
    for (int t=0; t<8; ++t) g |= (1-digit(f,7-t)) << t;
    return g;
}
bool in(const Tables& a,const Tables& b) { return (a & ~b).none(); }

void prepare() {
    Point p{0,1,2};
    int ix=0;
    do {
        for (int x=0; x<8; ++x)
            rearrange[ix][x]=digit(x,p[0])+2*digit(x,p[1])+4*digit(x,p[2]);
        ++ix;
    } while (std::next_permutation(p.begin(),p.end()));
    for (int r=0; r<256; ++r) {
        const auto v=rows(r);
        for (int x:v) for (int y:v) for (int z:v) {
            for (int f=128; f<256; f+=2) image3[r][f] |= 1 << at(f,x,y,z);
            for (int u:v) for (int w:v) {
                int out=0;
                for (int j=0;j<3;++j)
                    out |= (digit(x,j)+digit(y,j)+digit(z,j)>digit(u,j)+digit(w,j)) << j;
                image5[r] |= 1 << out;
            }
        }
        for (int b=0;b<8;++b) for (int f=128;f<256;f+=2)
            if (!digit(image3[r][f],b)) allows[r][b].set(f);
    }
}
bool separation(int r,int b,int num,int den) {
    // Homogeneous exact dual inequalities for strict rounding at num/den.
    // A returned witness proves the absence of the whole forbidden orthant.
    const auto v=rows(r);
    for (int i=0;i<=6;++i) for (int j=0;j<=6;++j) for (int k=0;k<=6;++k) {
        if (i+j+k==0) continue;
        Point w{i,j,k};
        bool ok=true;
        for (int x:v) {
            int s=0;
            for (int l=0;l<3;++l) s+=w[l]*(1-2*digit(b,l))*(den*digit(x,l)-num);
            if (s<0) {ok=false; break;}
        }
        if (ok) return true;
    }
    return false;
}
void geometries() {
    std::set<int> bad, parity_compatible;
    std::set<Pair> reps;
    for (int r=0;r<256;++r) {
        for (int b=0;b<8;++b) {
            assert(separation(r,b,1,3) == !digit(image3[r][0xea],b));
            assert(separation(r,b,2,3) == !digit(image3[r][0xa8],b));
            assert(digit(image5[r],b)==digit(image5[flipped(r,b)],0));
        }
        if ((r & 1) || !r) continue;
        bool supported=false;
        for (int a=0;a<4;++a) for (int b=0;b<4;++b) for (int c=0;c<4;++c) {
            std::set<int> values;
            for (int x:rows(r)) values.insert(a*digit(x,0)+b*digit(x,1)+c*digit(x,2));
            if (values.size()==1 && *values.begin()>0) supported=true;
        }
        assert(supported != bool(image5[r]&1));
        if (!supported) bad.insert(r);
    }
    int minimal=0;
    for (int r:bad) {
        bool small=true;
        for (int x:rows(r)) if (bad.count(r^(1<<x))) small=false;
        if (small) {
            ++minimal;
            reps.insert(orbit(r,0));
            if (!(image3[r][0x96]&1)) parity_compatible.insert(orbit(r,0).first);
        }
    }
    assert((reps==std::set<Pair>{{14,0},{106,0},{134,0},{152,0},{232,0}}));
    assert(parity_compatible==std::set<int>{134});
    assert(bad.size()==67 && minimal==13);
    std::cout << "2048 threshold separating tests per ratio; 67 AT failures, 13 minimal.\n";
}
int reversal_image(std::uint32_t f,int r) {
    const auto v=rows(r);
    int result=0;
    for(int a:v) for(int b:v) for(int c:v) for(int d:v) for(int e:v) {
        int y=0;
        for(int j=0;j<3;++j) {
            int input=digit(a,j)+2*digit(b,j)+4*digit(c,j)+8*digit(d,j)+16*digit(e,j);
            y |= ((f>>input)&1u) << j;
        }
        result |= 1<<y;
    }
    return result;
}
void structural_cover() {
    std::array<int,4> fns{0x80,0xfe,0xe8,0x96};
    std::array<std::set<Pair>,4> gs;
    for (int k=0;k<4;++k) {
        std::array<int,256> closure{};
        for (int r=0;r<256;++r) {
            int s=r;
            while (true) {
                int t=s|image3[s][fns[k]];
                if (t==s) break;
                s=t;
            }
            closure[r]=s;
            assert((r|image3[r][fns[k]])==s);
        }
        for (int r=0;r<256;++r) for (int b:rows(closure[r]&~r)) {
            bool small=true;
            for (int x:rows(r)) if (digit(closure[r^(1<<x)],b)) small=false;
            if (small) gs[k].insert(orbit(r,b));
        }
    }
    assert(gs[0].size()==4 && gs[1].size()==4 && gs[2].size()==4 && gs[3].size()==16);
    const Tables kclass=allows[41][1]&allows[22][7];
    Tables dualclass, mixed, linear;
    for (int f=128;f<256;f+=2) if (kclass[f]) dualclass.set(dual(f));
    for (int f:{0xea,0xec,0xf8,0xa8,0xc8,0xe0}) mixed.set(f);
    for (int f:{0xaa,0xcc,0xf0,0x96}) linear.set(f);
    std::map<std::string,int> multiplicities;
    Tables monotone;
    for(int f=128;f<256;f+=2) {
        bool increasing=true;
        for(int x=0;x<8;++x) for(int i=0;i<3;++i)
            if (digit(f,x)>digit(f,x|(1<<i))) increasing=false;
        if (increasing) monotone.set(f);
    }
    const std::array<std::uint32_t,2> reversals{0xcedcdcccu,0xf210f020u};
    std::array<std::array<int,256>,2> ri{};
    for(size_t i=0;i<reversals.size();++i) {
        auto w=reversals[i];
        assert(((w>>25)&1) && !((w>>24)&1) && ((w>>20)&1) && !((w>>21)&1));
        for(int r=0;r<256;++r) if(rows(r).size()<=3) ri[i][r]=reversal_image(w,r);
    }
    int count=0, easy=0, parity_cases=0, nonunate=0;
    for (auto a:gs[0]) for(auto o:gs[1]) for(auto m:gs[2]) {
        Tables t=allows[a.first][a.second]&allows[o.first][o.second]&allows[m.first][m.second];
        if (t[0x96]) {
            Tables possible=linear;
            for (int f:{0x8e,0xb2,0xd4}) possible.set(f);
            assert(in(t,possible));
        }
        for(auto p:gs[3]) {
            Tables u=t & allows[p.first][p.second];
            auto trimmed=u & ~mixed;
            assert(in(trimmed,kclass)||in(trimmed,dualclass));
            ++multiplicities[u.to_string()];
            ++count;
            bool at_ok=true;
            for(auto [r,b]:{a,o,m,p}) if (digit(image5[r],b)) at_ok=false;
            easy += at_ok || u[0xea] || u[0xa8];
            const bool structurally_unate=in(u,kclass)||in(u,dualclass)||in(u,monotone);
            bool has_reversal=false;
            for (const auto& images:ri) {
                bool compatible=true;
                for (auto [r,b]:{a,o,m,p}) if (digit(images[r],b)) compatible=false;
                has_reversal |= compatible;
            }
            assert(structurally_unate != has_reversal);
            nonunate += has_reversal;
        }
        for(int b=0;b<8;++b) {
            int r=flipped(134,b);
            Tables u=t & allows[r][b];
            if (u[0x96]) {
                ++parity_cases;
                assert((u & ~mixed)==linear);
            }
        }
    }
    assert(multiplicities.size()==14 && count==1024 && easy==328 && nonunate==64 && parity_cases>0);
    std::cout << "Independent closure census: " << count << " choices, "
              << multiplicities.size() << " minions, " << easy << " polynomial branches, " << nonunate << " with a reversal.\n";
}
void unary_and_single() {
    int pinned=0, pinned_easy=0, valid=0, easy=0;
    for (int r=0;r<256;++r) for (int s=0;s<256;++s) {
        auto passes=[r](int target) {
            for (int f:{0x80,0xfe,0xe8,0x96,0xea,0xa8})
                if (!(image3[r][f]&~target)) return true;
            return !(image5[r]&~target);
        };
        bool id=!(r&~s), neg=!(r&~flipped(s,7)), constant=!r||(s&129);
        if (id) {++pinned; pinned_easy+=passes(s);}
        if (id||neg||constant) {
            ++valid;
            easy+=constant||(id&&passes(s))||(neg&&passes(flipped(s,7)));
        }
    }
    assert(pinned==6561 && pinned_easy==6369 && valid==50267 && easy==50178);
    std::cout << "Single relation: " << pinned_easy << "/" << pinned << " pinned easy, "
              << easy << "/" << valid << " labeled unpinned easy.\n";
}
void large_positive_example() {
    // With the control on, m-1 data ones suffice. This permits two
    // complementary winners and exercises the unfolded case with six or more positives.
    for (int m=6;m<=9;++m) {
        const int data=(1<<m)-1, control=1<<m, full=data|control;
        auto win=[=](int x) {
            int support=x&data;
            return (x&control) ? __builtin_popcount(static_cast<unsigned>(support))>=m-1 : support!=0;
        };
        assert(win(1) && win(full^1));
        for (int x=0;x<=full;++x) for (int y=0;y<=full;++y) {
            if (!(x&y)) {
                assert(win(x)||win(y)||!win(x|y));
                assert(!win(x)||!win(y)||!win(full^(x|y)));
            }
            assert(win(x)||win(y)||win(full^(x&y)));
        }
        for (int x=0;x<=full;++x) {
            if ((x&3)==3 && !(x&control)) assert(win(x));
            if (!(x&7) && (x&control)) assert(!win(x));
        }
    }
    std::cout << "Unfolded NAND examples with 6 to 9 positive coordinates checked.\n";
}
int main() {
    prepare();
    geometries();
    structural_cover();
    unary_and_single();
    large_positive_example();
}
