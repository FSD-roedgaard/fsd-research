// Independent integer arithmetic check on triangular factors.
// The data consist of s blocks of n x n signed int64 G and L,
// in native endianness. G is scaled by 10^20, L by 10^13.
// This utility is intended only for input from audit_faces.py.
#include <iostream>
#include <cstdint>
#include <vector>
#include <stdexcept>
using Z=__int128;
using I=std::int64_t;
Z mag(Z x) {return x<0?-x:x;}
int main(int argc,char **argv) {
  if(argc!=2)return 1;
  int n=std::stoi(argv[1]); if(n<1 || n>1500)return 2;
  std::vector<I> G(n*n),L(n*n);
  if(!std::cin.read((char*)G.data(),n*n*sizeof(I)))return 3;
  if(!std::cin.read((char*)L.data(),n*n*sizeof(I)))return 4;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++) {
    if(mag(L[i*n+j])>10000000000000LL || (j>i && L[i*n+j]))return 5;
    if(G[i*n+j]!=G[j*n+i])return 6;
  }
  // Every product is at most 10^26. Even the whole row sum
  // is bounded by 1500*(2^63*10^6+1500*10^26)<2^110.
  std::vector<Z> slack(n);
  for (int i=0;i<n;i++)for(int j=0;j<=i;j++) {
    Z v=Z(G[i*n+j])*1000000;
    for(int k=0;k<=j;k++)v-=Z(L[i*n+k])*L[j*n+k];
    if(i==j)slack[i]+=v;
    else {slack[i]-=mag(v);slack[j]-=mag(v);}
  }
  for(auto s:slack) if(s<=15000000000000000LL)return 7; // 1.5e-10 times 10^26
  std::cout<<"PASS alternate integer factor check at dimension "<<n<<"\n";
}
