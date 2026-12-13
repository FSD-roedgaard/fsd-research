// Independent six-variable span enumeration. C++17. Do not use -DNDEBUG.
#ifdef NDEBUG
#error Assertions are part of this check
#endif
#include <cstdint>
#include <cassert>
#include <array>
#include <map>
#include <vector>
#include <set>
#include <iostream>
#include <algorithm>
using namespace std;
using word = uint64_t;
using list64 = vector<word>;
int bit(word v) { return __builtin_ctzll(v); }
struct Subspace {
   word row[64]{};
   word mask=0;
   int rank=0;
   word rest(word v) const {
      while(v & mask) v ^= row[bit(v & mask)];
      return v;
   }
   bool insert(word v) {
      v=rest(v);
      if(!v) return false;
      int i=bit(v);
      row[i]=v;mask|=word(1)<<i; ++rank;
      return true;
   }
   list64 basis() const { list64 v;for(word x:row) if(x) v.push_back(x);return v; }
   list64 all() const {
      list64 v{0};
      for(word x:basis()) {
         auto n=v.size();
         for(size_t j=0;j<n;j++) v.push_back(x^v[j]);
      }
      return v;
   }
   list64 canonical() const {
      list64 out;
      for(int i=0;i<64;i++) if(row[i]) {
         word p=word(1)<<i;
         out.push_back(p|rest(p));
      }
      return out;
   }
   int extra(word x, word y) const {
      x=rest(x); y=rest(y);
      return (!!x)+(y && y!=x);
   }
};
int product(int x,int y) { // polynomial convolution, then long division
   int n=0;
   for(int j=0;j<4;j++) if((x>>j)&1) n^=y<<j;
   for(int j=6;j>=4;j--) if((n>>j)&1) n^=19<<(j-4);
   return n;
}
using perm=array<int,64>;
word pull(word v,const perm& p){
   word w=0;
   for(int j=0;j<64;j++) if((v>>p[j])&1) w |= word(1)<<j;
   return w;
}
vector<perm> changes(const Subspace& L,const Subspace& U) {
   // Enumerate only 24 specific symmetries, and verify all of them directly.
   vector<perm> G;
   for(int d=0;d<4;d++)for(int a=1;a<16;a++) {
      int p[8];bool ok=true;
      for(int x=0;x<8;x++) {
         int val=x;
         for(int j=0;j<d;j++) val=product(val,val);
         p[x]=product(a,val);
         if(p[x]>=8)ok=false;
      }
      if(!ok)continue;
      for(int l=1;l<=3;l++)for(int r=1;r<=3;r++)if(l!=r){
         perm t;
         for(int x=0;x<8;x++)for(int y=0;y<8;y++){
            int z[4]={0,p[x],p[y],p[x]^p[y]};
            t[x+8*y]=z[l]+8*z[r];
         }
         assert(set<int>(t.begin(),t.end()).size()==64);
         for(word z:L.basis()) assert(L.rest(pull(z,t))==0);
         for(word z:U.basis()) assert(U.rest(pull(z,t))==0);
         G.push_back(t);
      }
   }
   assert(set<perm>(G.begin(),G.end()).size()==24);
   return G;
}
// Extend the attainable S by one multiplication in W, if possible.
bool step(Subspace& S,const Subspace& W) {
   auto all=S.all(), vectors=S.basis();
   for(word a:all) {
      word head[64]{},value[64]{};
      for(word b:vectors) {
         word prod=a&b;
         word v=W.rest(prod);
         while(v && head[bit(v)]) {
            prod^=value[bit(v)];v^=head[bit(v)];
         }
         if(v){head[bit(v)]=v;value[bit(v)]=prod;}
         else if(S.insert(prod))return true;
      }
   }
   return false;
}
// First closure step. A second operand b may be taken in L when S=L+<h>.
// For each b, compare the rank of multiplication by b modulo S and W.
// An output in W outside S exists iff the former rank is larger.
struct Pre {
   word b;
   Subspace Lb,Ub;
   bool possible(word h) const {
      int left=Lb.rank+Lb.extra(h,b&h);
      int right=Ub.rank+Ub.extra(h,b&h);
      return left-right>delta;
   }
   int delta;
};
void run(int type) {
   Subspace A,Base;
   word Q[4]{},x[6]{};
   for(int t=0;t<64;t++){
      int i=type?t%4:t%8, j=type?t/4:t/8;
      if(type==2 && i>=2) i ^= 4;
      for(int b=0;b<4;b++) if((product(i,j)>>b)&1) Q[b] |= word(1)<<t;
      for(int b=0;b<6;b++) if((t>>b)&1) x[b] |= word(1)<<t;
   }
   for(word a:x)A.insert(a);
   Base=A;for(word q:Q) Base.insert(q);
   assert(Base.rank==10);
   auto raw=A.all();
   set<word> planes;
   for(word a:raw) for(word b:raw) if(a!=0 && b!=0 && a!=b) planes.insert(A.rest(a&b));
   assert(planes.size()==651);
   int largest=0;
   for(word p:planes) {
      assert(Base.rest(p));
      Subspace D=Base;D.insert(p);
      Subspace rawspan=A;
      for(word v:planes) if(!D.rest(v)) rawspan.insert(v);
      assert(!step(rawspan,D)); // no further products inside D lie outside rawspan
      largest=max(largest,rawspan.rank);
   }
   assert(largest<11); // No 5-gate circuit at any first plane
   cout<<"six-bit global screen "<<type<<" planes "<<planes.size()<<" max raw span "<<largest<<"\n";
   vector<perm> G;
   if(type==0)G=changes(A,Base);
   set<word> done;
   set<list64> solutions;
   int reps=0,classes=0,selected=0,positive=0;
   for(word p:planes) {
      if(type && p!=A.rest(x[0]&x[1]))continue;
      if(done.count(p)) continue;
      reps++;
      for(auto& t:G)done.insert(A.rest(pull(p,t)));
      Subspace U=Base;U.insert(p);
      Subspace L=A;
      for(word v:planes)if(U.rest(v)==0)L.insert(v);
      // For products of two linear forms chosen from L which already lie in U,
      // all generated gates are in the current L.
      assert(L.rank<11);
      auto inputs=L.all();
      map<word,word> candidates;
      vector<Pre> filters;
      for(word a:inputs){
         for(word b:inputs) if(a<b) {
            word h=a&b,v=U.rest(h);
            if(v)candidates.emplace(v,h);
            else assert(!L.rest(h));
         }
         Pre pre{a,L,U,L.rank-U.rank};
         for(word b:L.basis()){pre.Lb.insert(a&b);pre.Ub.insert(a&b);}
         filters.push_back(pre);
      }
      for(auto [v,h]:candidates){
         ++classes;
         bool possible=false;
         for(const auto& f:filters)if(f.possible(h)){possible=true;break;}
         if(!possible)continue;
         ++selected;
         Subspace S=L,W=U;
         S.insert(h);W.insert(h);
         assert(step(S,W));
         while(S.rank<12 && step(S,W)) {}
         if(S.rank<12)continue;
         ++positive;
         assert(type==0);
         for(auto& t:G) {
            Subspace V;
            for(word a:S.basis()) V.insert(pull(a,t));
            assert(V.rank==12);
            solutions.insert(V.canonical());
         }
      }
   }
   if(type==0) {
      assert(done==planes);
      for(const auto& V:solutions) {
         Subspace span;
         for(word v:V)span.insert(v);
         for(word a:raw)for(word b:raw) if(a && b && a!=b) {
            auto pure=[](word z){return (z&255)*0x0101010101010101ULL==z;};
            if(pure(a) && pure(b))assert(span.rest(a&b));
         }
         cout<<"space";
         for(word v:V)cout<<" "<<v;
         cout<<"\n";
      }
   }
   cout<<"case "<<type<<" reps "<<reps<<" candidates "<<classes<<" pass_rank "<<selected
       <<" pass_closure "<<positive<<" distinct "<<solutions.size()<<"\n";
}
int main(){
   for(int t=0;t<3;t++)run(t);
}
