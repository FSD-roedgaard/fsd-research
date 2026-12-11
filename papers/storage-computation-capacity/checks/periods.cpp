// Exact finite review of residual sketches for all one-bit encoders on 4 raw bits.
// A candidate kernel K works iff some common final linear slope matches all
// target derivatives on every pair in the same stored cell separated by K.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
int main() {
    std::array<unsigned char,65536> dim{};
    for (unsigned S=1; S<65536; S+=2) {
        bool closed=true;
        for(int x=0;x<16 && closed;x++) if(S>>x&1)
            for(int y=0;y<16 && closed;y++) if(S>>y&1)
                if(!(S>>(x^y)&1)) closed=false;
        if(closed) dim[S]=__builtin_ctz(__builtin_popcount(S));
    }
    for(int h=0;h<16;h++) for(int S=0;S<65536;S++)
        if(S>>h&1) dim[S]=std::max(dim[S],dim[S^(1<<h)]);
    int products[4]={}; int deriv[4][16]={};
    for(int c=0;c<4;c++) for(int x=0;x<16;x++){
        const int p=((x&3)==3)+2*((x&12)==12);
        products[c]|=__builtin_parity(c&p)<<x;
    }
    for(int c=0;c<4;c++) for(int h=0;h<16;h++) for(int x=0;x<16;x++)
        deriv[c][h]|=(((products[c]>>x)^(products[c]>>(x^h)))&1)<<x;
    int maximum=0, maximum_zero=0;
    for(int e=0;e<65536;e++) {
        int collide[16]={};
        for(int h=0;h<16;h++) for(int x=0;x<16;x++)
            if(((e>>x)&1)==((e>>(x^h))&1)) collide[h]|=1<<x;
        int numerator=0;
        for(int c=0;c<4;c++){
            int best=0;
            for(int l=0;l<16;l++){
                int allowed=0;
                for(int h=0;h<16;h++) {
                    int mismatch=deriv[c][h] ^ (__builtin_parity(l&h)?65535:0);
                    if(!(mismatch & collide[h])) allowed|=1<<h;
                }
                best=std::max(best,int(dim[allowed]));
            }
            numerator += 1<<best; // 16 times sum 2^(-r), r=4-dim(K).
        }
        if(numerator>50) return EXIT_FAILURE;
        maximum=std::max(maximum,numerator);
        if(e==0||e==65535) maximum_zero=std::max(maximum_zero,numerator);
    }
    std::cout<<"PASS all 65536 one-bit encoders times four targets and all final slopes and raw period spaces. Max 16*sum 2^(-r) = "<<maximum<<" (one-bit cap 50). Constant encoders give "<<maximum_zero<<" (zero-bit cap 25).\n";
}
