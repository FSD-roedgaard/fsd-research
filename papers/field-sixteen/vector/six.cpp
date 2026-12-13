// Complete closure check on six input bits, with free affine gates.
// No solver, randomization, or orbit reduction. Run without -DNDEBUG.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error "Assertions are required"
#endif

// Truth table bit i stores the value at input i. XOR is addition, AND multiplication.
// Gate values are represented with value zero at zero. The omitted constant is free.
using Word=uint64_t;
using List=vector<Word>;
struct Space {
    array<Word,32> row{};
    int dim=0;
    Word reduce(Word x) const {
        for (int i=0; i<dim && x; ++i) x=min(x,x^row[i]);
        return x;
    }
    bool add(Word x){
        x=reduce(x);
        if (!x) return false;
        int i=dim++;
        assert(dim<=32);
        while (i && row[i-1]<x){row[i]=row[i-1];--i;}
        row[i]=x;
        return true;
    }
    List span() const {
        assert(dim<=12);
        List s={0};
        for (int i=0; i<dim; ++i)
            for(int j=0; j<(1<<i); ++j) s.push_back(s[j]^row[i]);
        return s;
    }
};

int field(int x,int y){
    int z=0;
    while(x){
        if(x&1) z^=y;
        x>>=1;
        y<<=1;
        if(y&16)y^=19;   // t^4+t+1
    }
    return z;
}
Word bit(int i){return Word(1)<<i;}

// For each a in current, find the kernel of b -> ab mod W on current.
// An independent product of any kernel vector suffices. Tracking the product
// through elimination avoids enumerating b explicitly.
bool grow(Space& current,const Space& W){
    for(Word a:current.span()){
        array<Word,12> keys{},products{};
        int n=0;
        for (int j=0; j<current.dim; ++j){
            Word y=a&current.row[j], x=W.reduce(y);
            for(int i=0; i<n && x; ++i){
                if((x^keys[i])<x){x^=keys[i];y^=products[i];}
            }
            if(!x){
                if(current.add(y))return true;
                continue;
            }
            int k=n++;
            while(k && keys[k-1]<x){
                keys[k]=keys[k-1]; products[k]=products[k-1]; --k;
            }
            keys[k]=x;products[k]=y;
        }
    }
    return false;
}

// Optional fast rejection when the span after L*L is only L+<h>.
// S = L + bL. Need hb in S+U+<h> but outside S+<h>.
// U includes L. The argument for necessity appears in the manuscript.
struct Filter {Word b; Space S,SU;};
bool can_extend(Word h,const vector<Filter>& filters){
    for(const auto& f:filters){
        Word v=h&f.b,z=f.SU.reduce(v);
        if(z && z!=f.SU.reduce(h))continue;
        Word w=f.S.reduce(v);
        if(w && w!=f.S.reduce(h))return true;
    }
    return false;
}

void check(int type){
    // Type A: x,y both 0..7. B: x=0,1,2,3. C: x=0,1,6,7. B,C use all y.
    Space raw;
    for(int i=0;i<6;++i){
        Word a=0;
        for(int j=0;j<64;++j)if(j&(1<<i))a|=bit(j);
        raw.add(a);
    }
    List linear=raw.span();
    Word x01=0;
    for(int j=3;j<64;j+=4)x01|=bit(j);
    assert(raw.reduce(x01)==raw.reduce(linear[1]&linear[2]));
    Space target=raw;
    for(int i=0;i<4;++i){
        Word a=0;
        for(int j=0;j<64;++j){
            int x=(type==0 ? j%8 : j%4), y=(type==0 ? j/8 : j/4);
            if(type==2 && x>=2)x^=4;
            if(field(x,y)&(1<<i))a|=bit(j);
        }
        target.add(a);
    }
    assert(target.dim==10);
    List planes;
    // Three nonzero elements i,j,i^j of a binary plane. One ordered pair each.
    for(int i=1;i<64;++i)for(int j=i+1;j<64;++j)
        if(j<(i^j))planes.push_back(raw.reduce(linear[i]&linear[j]));
    sort(planes.begin(),planes.end());
    assert(planes.size()==651 && adjacent_find(planes.begin(),planes.end())==planes.end());
    for(auto p:planes)assert(target.reduce(p)!=0);

    int first=0,maximum=0,total=0,filtered=0,successful=0;
    for(Word p:planes){
        // The B,C assertions only concern a first gate using x alone.
        if(type && p!=raw.reduce(linear[1]&linear[2]))continue;
        ++first;
        Space U=target;
        U.add(p);
        assert(U.dim==11);
        Space L=raw;
        for(auto a:planes)if(!U.reduce(a))L.add(a);
        assert(L.dim<11);
        maximum=max(maximum,L.dim);
        // W = U + <h>. Simultaneously collect all products of L lying in W.
        map<Word,Space> candidates;
        List T=L.span();
        for(int i=1;i<(int)T.size();++i)for(int j=i+1;j<(int)T.size();++j){
            if(j>=(i^j))continue;
            Word product=T[i]&T[j], key=U.reduce(product);
            if(!key){assert(!L.reduce(product));continue;}
            candidates.try_emplace(key,L).first->second.add(product);
        }
        vector<Filter> filters;
        for(Word b:T){
            Space S=L,SU=U;
            for(int i=0;i<L.dim;++i){
                S.add(b&L.row[i]);SU.add(b&L.row[i]);
            }
            assert(S.dim-L.dim==SU.dim-U.dim);
            filters.push_back({b,S,SU});
        }
        for(const auto& item:candidates){
            ++total;
            Space W=U; W.add(item.first);
            Space current=item.second;
            assert(W.dim==12 && current.dim>L.dim);
            if(current.dim==L.dim+1){
                Word h=0;
                for (int i=0;i<current.dim;++i)
                    if(L.reduce(current.row[i])){h=current.row[i];break;}
                assert(h && U.reduce(h)==item.first);
                if(!can_extend(h,filters))continue;
            }
            ++filtered;
            while(current.dim<12 && grow(current,W)){}
            if(current.dim<12)continue;
            ++successful;
            // A successful W must itself be generated by raw products in these instances.
            Space basis=raw;
            for(auto v:planes)if(!W.reduce(v))basis.add(v);
            assert(type==0 && basis.dim==12);
            cout<<"W "<<p<<" "<<item.first<<"\n";
        }
    }
    assert(first==(type?1:651));
    cout<<"summary "<<char('A'+type)<<" "<<first<<" "<<maximum<<" "
        <<total<<" "<<filtered<<" "<<successful<<"\n";
}
int main(){
    for(int i=0;i<3;++i)check(i);
}
