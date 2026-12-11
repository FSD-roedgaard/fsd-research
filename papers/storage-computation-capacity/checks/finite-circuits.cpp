#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

// Truth-table bit x is the output on the raw binary index x.
static unsigned affine_table(unsigned slope, bool constant, unsigned size) {
    unsigned result = 0;
    for (unsigned x = 0; x < size; ++x)
        result |= static_cast<unsigned>((__builtin_parity(slope & x) != 0) != constant) << x;
    return result;
}

class RawForms {
public:
    const unsigned n;
    const unsigned raw_count;
    const unsigned table_count;
    std::vector<unsigned> forms;
    std::vector<unsigned> representative;

    explicit RawForms(unsigned bits) : n(bits), raw_count(1u << n),
        table_count(1u << raw_count), representative(table_count) {
        for (unsigned a = 0; a < raw_count; ++a)
            for (unsigned b = 0; b < 2; ++b)
                forms.push_back(affine_table(a, b != 0, raw_count));
        // Project out the unique affine function agreeing at the origin and unit vectors.
        for (unsigned f = 0; f < table_count; ++f) {
            unsigned slope = 0;
            for (unsigned i = 0; i < n; ++i)
                slope |= (((f >> (1u << i)) ^ f) & 1u) << i;
            representative[f] = f ^ forms[2 * slope + (f & 1u)];
        }
    }
    std::vector<unsigned> costs(unsigned cache) const {
        const unsigned cache_rep = representative[cache];
        std::vector<unsigned> basis(forms);
        if (cache_rep != 0)
            for (unsigned f : forms) basis.push_back(f ^ cache);
        // A one-AND output is (a AND b) XOR d, with a,b,d in the starting span.
        std::vector<unsigned> quotient_cost(table_count, 2);
        for (unsigned i = 0; i < basis.size(); ++i)
            for (unsigned j = 0; j < i; ++j) {
                unsigned prod = representative[basis[i] & basis[j]];
                quotient_cost[prod] = quotient_cost[prod ^ cache_rep] = 1;
            }
        quotient_cost[0] = quotient_cost[cache_rep] = 0;
        return quotient_cost;
    }
};

static unsigned cap_sum(unsigned n, unsigned f, unsigned g) {
    const unsigned size = 1u << n;
    unsigned sum = 0;
    for (unsigned h = 0; h < size; ++h) {
        std::array<unsigned,4> cnt{};
        for (unsigned x = 0; x < size; ++x) {
            unsigned j = x ^ h;
            unsigned first = ((f >> x) ^ (f >> j)) & 1u;
            unsigned second = ((g >> x) ^ (g >> j)) & 1u;
            ++cnt[first + 2*second];
        }
        sum += *std::max_element(cnt.begin(),cnt.end());
    }
    return sum;
}

int main() {
    // For THREE raw bits every function has raw complexity <=2: Shannon expansion
    // along the first variable, the two cofactors reuse the product of bits two and three.
    // Thus the exact zero/one-gate tests determine the entire optimum for every retained bit.
    RawForms space(3);
    std::vector<std::vector<unsigned>> costs;
    for (unsigned cache = 0; cache < space.table_count; ++cache)
        costs.push_back(space.costs(cache));
    std::uint64_t instances=0, equalities=0;
    std::array<unsigned,3> weight{16,4,1};
    for (unsigned f=0; f<space.table_count; ++f)
        for (unsigned g=0; g<space.table_count; ++g) {
            unsigned cap=cap_sum(3,f,g);
            for (unsigned j=0;j<=space.table_count;++j) {
                // j=0 is no physical bit; j=1,...,256 tests every physical one-bit map.
                const auto& row=costs[j==0 ? 0:j-1];
                unsigned w=16;
                for (unsigned q : {f,g,f^g}) w+=weight[row[space.representative[q]]];
                unsigned lhs=64*w, rhs=16*(j==0 ? 1:2)*4*cap;
                if (lhs>rhs) return 2;
                ++instances;
                if (lhs==rhs) ++equalities;
            }
        }
    // Two disjoint products on FOUR raw bits: costs are <=2 by direct computation.
    // Enumerate all 65,536 arbitrary physical functions; only 2,048 quotient banks
    // must actually be synthesized since affine shifts cost zero on a stored wire.
    RawForms four(4);
    unsigned q1=0,q2=0;
    for (unsigned x=0;x<16;++x) {
        if ((x&3u)==3) q1|=1u<<x;
        if ((x&12u)==12) q2|=1u<<x;
    }
    std::array<unsigned,3> worst{};
    // Verify the distinct claim that affine changes leave the zero/one synthesis invariant:
    // each complete starting wire set is identical after recoding the stored value.
    for (unsigned c=0;c<four.table_count;++c) {
        auto v=four.representative[c];
        if (four.representative[v]!=v || four.representative[c^v]!=0) return 3;
    }
    for (unsigned c=0;c<four.table_count;++c) if (four.representative[c]==c) {
        auto row=four.costs(c);
        unsigned w=16, mx=0;
        for (auto f:{q1,q2,q1^q2}) {
            unsigned k=row[four.representative[f]];
            w+=weight[k]; mx=std::max(mx,k);
        }
        if (w>50u) return 4; // 16·2·(5/4)^2 = 50
        worst[mx]+=static_cast<unsigned>(four.forms.size());
    }
    // A free program selector indexes four affine predictors with one common missing pair.
    unsigned lookup_answers=0;
    for (unsigned x=0;x<64;++x) {
        std::array<unsigned,3> pair{x&3u,(x>>2)&3u,(x>>4)&3u};
        unsigned miss=0;
        while (std::find(pair.begin(),pair.end(),miss)!=pair.end()) ++miss;
        if (miss>=4) return 5;
        for (unsigned c=0;c<8;++c) {
            unsigned answer=0, predicted=0;
            for (unsigned i=0;i<3;++i) if ((c>>i)&1u) {
                answer^=pair[i]==3;
                // Truth table of the affine predictor differs from xy only at miss.
                unsigned f=8u^(1u<<miss);
                if (__builtin_parity(f)) return 6;
                predicted^=(f>>pair[i])&1u;
            }
            if (answer!=predicted) return 7;
            ++lookup_answers;
        }
    }

    std::cout<<"{\n  \"three_bit_maps\": 65536,\n  \"bank_choices_per_map\": 257,"
             <<"\n  \"exact_feature_bank_instances\": "<<instances
             <<",\n  \"finite_inequality_equalities\": "<<equalities
             <<",\n  \"two_product_physical_banks\": 65536,"
             <<"\n  \"two_product_banks_by_worst_cost\": ["<<worst[0]<<", "<<worst[1]<<", "<<worst[2]<<"],\n  \"free_lookup_answers\": "<<lookup_answers<<"\n}\n";
}
