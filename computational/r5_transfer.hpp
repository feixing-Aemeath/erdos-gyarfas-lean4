#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace boundary {
using Mask = std::uint64_t;
using Face = std::array<int, 3>;
constexpr Face outer{0,1,2};
constexpr std::array<Face,3> faces{{{1,2,3},{0,2,3},{0,1,3}}};

// Pair (a,b) is indexed by the omitted label 3-a-b. Its two entries
// separate paths avoiding that label from paths containing it internally.
struct State {
    std::array<Mask,6> paths{};
    std::array<int,3> degree{};
    auto operator<=>(const State&) const = default;
};
inline State relabel(const State& s, const Face& labels) {
    State r;
    for (int i=0;i<3;++i) {
        r.degree[labels[i]]=s.degree[i];
        for (int t=0;t<2;++t) r.paths[2*labels[i]+t]=s.paths[2*i+t];
    }
    return r;
}
inline std::vector<State> orbit(const State& s) {
    Face perm=outer;
    std::vector<State> out;
    do {out.push_back(relabel(s,perm));} while (std::next_permutation(perm.begin(),perm.end()));
    std::sort(out.begin(),out.end());
    out.erase(std::unique(out.begin(),out.end()),out.end());
    return out;
}
inline Mask convolve(Mask a, Mask b) {
    Mask r=0;
    while (a) {r |= b << std::countr_zero(a); a &= a-1;}
    return r;
}
struct Policy { Mask forbidden; int longest; bool cubic; };
struct Atom { const State* state; Face labels; };
struct Arc { int to, inside, source; Mask lengths; };

// All input interiors are disjoint, all three terminal edges are absent.
// Each input contributes at most one nonempty run to a simple path with
// endpoints on the macro bag, or to a cycle meeting another constituent:
// two separated runs would need four distinct boundary vertices.
inline bool transfer(const Policy& policy, const Atom* sources, int size,
                     bool tetrahedron, int edges, bool finish, State& out) {
    std::array<int,4> deg{};
    std::array<std::array<Arc,32>,4> arcs{};
    std::array<int,4> used{};
    out={};
    auto arc=[&](int a,int b,int mid,int id,Mask mask) {
        if (!mask) return;
        arcs[a][used[a]++]={b,mid,id,mask};
        arcs[b][used[b]++]={a,mid,id,mask};
    };
    for (int j=0;j<size;++j) {
        auto [s,v]=sources[j];
        for (int k=0;k<3;++k) {
            deg[v[k]]+=s->degree[k];
            int a=v[(k+1)%3], b=v[(k+2)%3];
            arc(a,b,0,j,s->paths[2*k]);
            arc(a,b,1<<v[k],j,s->paths[2*k+1]);
        }
    }
    for (int k=0;k<3;++k) if (edges>>k&1) {
        int a=tetrahedron?k:(k+1)%3, b=tetrahedron?3:(k+2)%3;
        arc(a,b,0,size+k,2);
        ++deg[a];++deg[b];
    }
    if (policy.cubic && *std::max_element(deg.begin(),deg.end())>3) return false;
    if (tetrahedron && deg[3]<3) return false;
    for (int i=0;i<3;++i) {
        if (finish && deg[i]<3) return false;
        out.degree[i]=std::min(deg[i],3);
    }
    const Mask shortLengths=(Mask(1)<<policy.longest)-1;
    for (int start=0;start<(tetrahedron?4:3);++start) {
        auto walk=[&](auto&& self,int at,int seen,int components,Mask lens)->bool {
            for (int i=0;i<used[at];++i) {
                const auto [v,inside,source,options]=arcs[at][i];
                if ((components>>source&1) || (seen&inside)) continue;
                if ((seen>>v&1) && v!=start) continue;
                Mask lengths=convolve(lens,options);
                if (v==start) {
                    if (lengths & policy.forbidden) return false;
                    continue;
                }
                lengths &= shortLengths;
                if (!lengths) continue;
                int visited=seen|inside|(1<<v);
                if (!finish && start<v && v<3) {
                    int missing=3-start-v;
                    out.paths[2*missing+((visited>>missing)&1)] |= lengths;
                }
                if (!self(self,v,visited,components|(1<<source),lengths)) return false;
            }
            return true;
        };
        if (!walk(walk,start,1<<start,0,1)) return false;
    }
    return true;
}
}
