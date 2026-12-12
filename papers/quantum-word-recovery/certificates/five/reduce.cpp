// Portable with Clang or GCC and signed __int128. Use assertions enabled.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <iostream>
#include <algorithm>
#include <string>
#include <vector>
#include <unordered_map>
using namespace std;
using wide=__int128;
using num=int64_t;
constexpr int n=6826,m=76;
constexpr num bound=100000000000000LL;
// m*(n*bound)^2 < 3.55e37 < 2^127. Every partial sum of either
// Gram's coefficients, regardless of reordering, respects this bound.
struct Word{int len=0, mask=0; int a[12]={};};
vector<Word> words(1);
void initialize(){
 for(size_t i=0;words[i].len<6;i++){
  Word w=words[i];
  for(int k=0;k<5;k++)if(!w.len || w.a[w.len-1]!=k){
   Word y=w; y.mask^=(1<<k);y.a[y.len++]=k;words.push_back(y);
  }
 }
 assert(words.size()==n);
}
int canonical(const int* a,int n,int step){
 int ret=1,k=0,dict[5]={-1,-1,-1,-1,-1};
 for(int j=0;j<n;j++){
  int& v=dict[a[j*step]];
  if(v<0)v=k++;
  ret=5*ret+v;
 }
 return ret;
}
int merge(const Word& x,const Word& y){
 int p=0;
 while(p<min(x.len,y.len)&&x.a[p]==y.a[p])p++;
 int a[12],n=0;
 for(int j=x.len-1;j>=p;j--)a[n++]=x.a[j];
 for(int j=p;j<y.len;j++)a[n++]=y.a[j];
 if(n==0)return 1;
 return min(canonical(a,n,1),canonical(a+n-1,n,-1));
}
string show(wide x){
 if(x==0)return "0";
 if(x<0)return "-"+show(-x);
 string s;
 while(x){s.push_back('0'+x%10);x/=10;}
 reverse(s.begin(),s.end());return s;
}
struct Coeff {wide a=0,b=0;};
struct Row {num f[m],h[m];};
int main(){
 ios::sync_with_stdio(false);
 initialize();
 num u,v,s,r,c;
 assert(cin>>u>>v>>s>>r>>c);
 assert(r==m&&c==n&&u>0&&v>0&&s==bound);
 vector<Row> rows(n);
 wide den=0;
 for(int g=0;g<2;g++)for(int i=0;i<m;i++){
  num t[32]={},sum=0;
  for(int j=0;j<n;j++){
   num x;
   assert(cin>>x);assert(-bound<=x&&x<=bound);
   (g?rows[j].h:rows[j].f)[i]=x;
   t[words[j].mask]+=x;sum+=x;
  }
  if(g)assert(sum==0);
  else{for(num x:t)assert(x==t[0]);den+=(wide)sum*sum;}
 }
 string extra; assert(!(cin>>extra) && cin.eof());
 assert(den>0);
 cout<<u<<" "<<v<<" "<<show(den)<<" "<<show((wide)s*s)<<"\n";
 unordered_map<int,Coeff> out;
 out.reserve(120000);
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
  auto& z=out[merge(words[i],words[j])];
  wide a=0,b=0;
  const Row& x=rows[i];const Row& y=rows[j];
  for(int k=0;k<m;k++){
   a+=(wide)x.f[k]*y.f[k];
   b+=(wide)x.h[k]*y.h[k];
  }
  z.a+=i==j?a:2*a; z.b+=i==j?b:2*b;
 }
 assert(out.size()==117765);
 for(auto& [w,z]:out)cout<<w<<" "<<show(z.a)<<" "<<show(z.b)<<"\n";
}
