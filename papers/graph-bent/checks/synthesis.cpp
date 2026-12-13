// Exact short-circuit search. All functions on at most six inputs fit in one word.
// No floating-point operations or SAT certificates are needed.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using U=std::uint64_t;
using Gate=std::pair<unsigned,unsigned>;
struct Basis {
    std::array<U,64> pivots{};
    U reduce(U a)const {
        while(a){auto h=63-__builtin_clzll(a);if(!pivots[h])break;a^=pivots[h];}
        return a;
    }
    void add(U a){a=reduce(a);if(a)pivots[63-__builtin_clzll(a)]=a;}
};
std::vector<Gate> planes(int k){
    std::vector<Gate> out;
    for(unsigned i=1;i<(1u<<k);++i)
        for(unsigned j=i+1;j<(1u<<k);++j)
            if(j<(i^j))out.emplace_back(i,j);
    assert(out.size()*6==((1u<<k)-1)*((1u<<k)-2));
    return out;
}
using Wires=std::array<U,256>;
Wires variables(int n){
    Wires w{};
    for(int j=0;j<n;++j){
        U z=0;
        for(int r=0;r<(1<<n);++r)if((r>>j)&1)z|=U(1)<<r;
        for(int a=0;a<(1<<j);++a)w[(1<<j)+a]=z^w[a];
    }
    return w;
}
void adjoin(Basis &b,const Wires &w,int n,U z){
    b.add(z);
    for(int j=0;j<n;++j)b.add(z&w[1<<j]);
}
U full(int n){return n==6?~U(0):(U(1)<<(1<<n))-1;}
std::array<U,3> lower{};
void test_readout(int s){
    // x=(v_0,v_1,v_2,u_0,...,u_{s-1}) and h=sum u_i P_i(v)
    const int n=3+s;
    Wires w=variables(n);
    std::array<U,3> P{w[1]&w[2],w[1]&w[4],w[2]&w[4]};
    U target=0;
    Basis start;
    start.add(full(n));
    for(int j=0;j<n;++j)adjoin(start,w,n,w[1<<j]);
    for(int j=0;j<s;++j)target^=P[j]&w[8<<j];
    // P_j among AND wires gives an explicit matching quadratic readout.
    Basis upper=start;
    for(int j=0;j<s;++j)adjoin(upper,w,n,P[j]);
    assert(!upper.reduce(target));
    const auto first=planes(n),second=planes(n+1);
    assert(start.reduce(target));
    if(s==1){lower[0]=1;return;}
    for(auto [a,b]:first){
        U g=w[a]&w[b];
        Basis step=start;
        adjoin(step,w,n,g);
        assert(step.reduce(target));
        if(s==2){++lower[1];continue;}
        for(int j=0;j<(1<<n);++j)w[(1<<n)+j]=g^w[j];
        for(auto [c,d]:second){
            U h=w[c]&w[d];
            Basis last=step;
            adjoin(last,w,n+1,h);
            ++lower[2];
            assert(last.reduce(target));
        }
    }
}
int main(){
#ifdef NDEBUG
#error Keep assertions enabled
#endif
    for(int s=1;s<=3;++s)test_readout(s);
    // Enumerate every 5-variable circuit with at most two ANDs.
    Wires w=variables(5);
    auto f=planes(5),s=planes(6);
    Basis affine;
    affine.add(full(5));
    for(int j=0;j<5;++j)affine.add(w[1<<j]);
    U q=w[8]&w[16];
    std::array<U,256> h{};
    std::array<int,256> best{};
    for(int t=0;t<256;++t){
        for(int i=0;i<32;++i)if((t>>(i&7))&1)h[t]|=U(1)<<i;
        best[t]=3;
    }
    // Only 16 classes modulo affine on the first three variables.
    std::vector<int> reps;
    std::array<int,256> rep{};
    for(int t=0;t<256;++t){
        int r=0;while(r<t&&affine.reduce(h[t]^h[r]))++r;
        rep[t]=r;if(t==r)reps.push_back(t);
    }
    assert(reps.size()==16);
    unsigned schedules=0;
    for(auto [a,b]:f){
        U g=w[a]&w[b];
        Basis u=affine;
        u.add(g);
        for(auto t:reps)if(!u.reduce(q^h[t]))best[t]=1;
        for(int j=0;j<32;++j)w[32+j]=w[j]^g;
        for(auto [c,d]:s){
            ++schedules;
            Basis v=u;v.add(w[c]&w[d]);
            for(auto t:reps)if(best[t]==3&&!v.reduce(q^h[t]))best[t]=2;
        }
    }
    std::array<unsigned,4> hist{};
    for(int t=0;t<256;++t){
        int expected;
        if(!affine.reduce(h[t]))expected=1;
        else if(__builtin_popcount(t)&1)expected=3;
        else expected=2;
        assert(best[rep[t]]==expected);
        ++hist[expected];
    }
    std::cout<<"{\"quadratic_readout_lower_schedules\":["<<lower[0]<<","<<lower[1]<<","<<lower[2]
        <<"],\"direct_sum_two_AND_schedules\":"<<schedules<<",\"direct_sum_histogram_1_to_3\":["
        <<hist[1]<<","<<hist[2]<<","<<hist[3]<<"]}\n";
}
