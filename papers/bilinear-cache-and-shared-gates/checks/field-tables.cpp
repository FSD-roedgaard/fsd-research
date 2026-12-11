// Exhaustive optimal decoder for one arbitrary binary field-valued gate.
// Its entire q-by-q truth table is optimized by plurality in each input fiber.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using Vec = std::vector<int>;
using Rows = std::vector<Vec>;
int power(int q, int n) {
    int r = 1;
    while (n-- > 0) r *= q;
    return r;
}
Vec digits(int x, int q, int n) {
    Vec v(n);
    for (int &a : v) { a = x % q; x /= q; }
    return v;
}
int inner(const Vec &u, const Vec &v, int q) {
    int r = 0;
    for (int i = 0; i < int(u.size()); ++i) r += u[i] * v[i];
    return r % q;
}
int rank(Vec m, int n, int q) {
    int row = 0;
    for (int col = 0; col < n; ++col) {
        int pivot = row;
        while (pivot < n && m[pivot*n + col] == 0) ++pivot;
        if (pivot == n) continue;
        for (int j = 0; j < n; ++j) std::swap(m[row*n+j],m[pivot*n+j]);
        int val = m[row*n+col];
        for (int i = row + 1; i < n; ++i) {
            int factor = m[i*n+col];
            for (int j = col; j < n; ++j)
                m[i*n+j] = (q*q + val*m[i*n+j] - factor*m[row*n+j]) % q;
        }
        ++row;
    }
    return row;
}
void exhaustive(int q, int n, bool bank, const Vec &masks) {
    const int t=2*n+int(bank), N=power(q,2*n);
    Rows raw, targets;
    for (int z=0; z<N; ++z) {
        Vec x=digits(z,q,2*n);
        if (bank) x.push_back(x[0]*x[n]%q);
        raw.push_back(x);
    }
    Vec dists;
    for (int mask : masks) {
        Vec m=digits(mask,q,n*n), f;
        int d=n;
        for (int c=0; c<(bank?q:1); ++c) {
            Vec res=m;
            res[0]=(res[0]+q-c)%q;
            d=std::min(d,rank(res,n,q));
        }
        for (const Vec &z : raw) {
            int a=0;
            for (int i=0; i<n; ++i) for (int j=0; j<n; ++j)
                a += m[n*i+j]*z[i]*z[n+j];
            f.push_back(a%q);
        }
        dists.push_back(d);
        targets.push_back(f);
    }
    Vec best(masks.size());
    long long planes=0, decoders=0;
    for (int i=0; i<t; ++i) for (int j=i+1; j<t; ++j) {
        std::vector<std::pair<int,int>> positions;
        for (int l=i+1; l<t; ++l) if (l!=j) positions.push_back({0,l});
        for (int l=j+1; l<t; ++l) positions.push_back({1,l});
        for (int v=0; v<power(q,int(positions.size())); ++v) {
            Rows a(2,Vec(t));
            a[0][i]=a[1][j]=1;
            Vec coeff=digits(v,q,int(positions.size()));
            for (int k=0;k<int(positions.size());++k)
                a[positions[k].first][positions[k].second]=coeff[k];
            ++planes;
            Vec bucket(N);
            for (int z=0;z<N;++z) bucket[z]=q*inner(raw[z],a[0],q)+inner(raw[z],a[1],q);
            for (int h=0;h<power(q,t-2);++h) {
                ++decoders;
                Vec w(t), c=digits(h,q,t-2), offset(N);
                int p=0;
                for (int k=0;k<t;++k) if (k!=i && k!=j) w[k]=c[p++];
                for (int z=0;z<N;++z) offset[z]=inner(raw[z],w,q);
                for (size_t u=0;u<masks.size();++u) {
                    int count[9][3]={};
                    for (int z=0;z<N;++z) ++count[bucket[z]][(targets[u][z]+q-offset[z])%q];
                    int good=0;
                    for (int b=0;b<q*q;++b) good+=*std::max_element(count[b],count[b]+q);
                    best[u]=std::max(best[u],good);
                }
            }
        }
    }
    Vec histogram(n+1);
    for (size_t u=0;u<best.size();++u) {
        ++histogram[dists[u]];
        int p=power(q,std::max(0,dists[u]-1));
        assert(best[u]*q*p==N*(p+q-1));
    }
    std::cout << "q=" << q << " n=m=" << n << " cache(e11)=" << bank
        << " targets=" << masks.size() << " raw_words=" << N << " operand_planes=" << planes
        << " output_cosets_total=" << decoders << " rank_distance_histogram=";
    for (auto x:histogram) std::cout << " " << x;
    std::cout << " PASS\n";
}
int main() {
    Vec ternary(81);
    for(int i=0;i<81;++i) ternary[i]=i;
    Vec binary={0,1,2,3,17,27,84,98,105,170,273,284,317,455,503,511};
    for (bool cached : {false,true}) {
        exhaustive(3,2,cached,ternary);
        exhaustive(2,3,cached,binary);
    }
}
