#include "r4_direct_heap.hpp"
#include "r5_transfer.hpp"
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <sys/resource.h>

using namespace boundary;
struct Op {
    bool tetra;
    int size, edges;
    std::array<int,3> child{};
    std::array<Face,3> into{};
};
struct Node { State raw; std::vector<Face> permutations; Op op; };

struct Search {
    Policy policy;
    bool linear;
    std::string name;
    int maxOrder;
    long long budget, attempts=0, passed=0;
    bool limited=false, found=false;
    std::map<State,int> seen;
    std::vector<Node> nodes;
    std::vector<std::vector<int>> level;

    void materialize(int index,Face vertices,int& fresh,std::vector<std::pair<int,int>>& edges) {
        const Op& op=nodes[index].op;
        std::array<int,4> bag{vertices[0],vertices[1],vertices[2],-1};
        if (op.tetra) bag[3]=fresh++;
        for (int i=0;i<op.size;++i) {
            Face child;
            for (int j=0;j<3;++j) child[j]=bag[op.into[i][j]];
            materialize(op.child[i],child,fresh,edges);
        }
        if (op.tetra) for (int j=0;j<3;++j) if (op.edges>>j&1) edges.emplace_back(bag[j],bag[3]);
    }
    void save(int index,int edgeMask,int n) {
        int fresh=3;
        std::vector<std::pair<int,int>> edges;
        materialize(index,outer,fresh,edges);
        if (fresh != n+3) throw std::logic_error("grammar size");
        for (int j=0;j<3;++j) if (edgeMask>>j&1) edges.emplace_back((j+1)%3,(j+2)%3);
        std::ofstream f(name+".edges");
        f<<fresh<<' '<<edges.size()<<'\n';
        for (auto [a,b]:edges) f<<a<<' '<<b<<'\n';
        // Reverse creation order is a valid width-three elimination order.
        std::ofstream order(name+".order");
        for (int i=fresh-1;i>=0;--i) order<<i<<' ';
        order<<'\n';
    }
    void accept(int n,const State& s,const Op& op) {
        auto variants=orbit(s);
        auto [it,newKey]=seen.emplace(variants.front(),nodes.size());
        if (!newKey) return;
        if (nodes.size()>=85000) {limited=true;return;}
        Node item{s,{},op};
        Face p=outer;
        std::vector<State> choices;
        do {
            State v=relabel(s,p);
            if (std::find(choices.begin(),choices.end(),v)==choices.end()) {
                choices.push_back(v);item.permutations.push_back(p);
            }
        } while (std::next_permutation(p.begin(),p.end()));
        int id=nodes.size();
        nodes.push_back(item);level[n].push_back(id);
        Atom a{&nodes[id].raw,outer};
        for (int es=0;es<8;++es) {
            State ignore;
            if (!transfer(policy,&a,1,false,es,true,ignore)) continue;
            save(id,es,n);found=true;break;
        }
    }
    void offer(int n,Op& op) {
        if (attempts>=budget) {limited=true;return;}
        ++attempts;
        std::array<Atom,3> a{};
        for (int i=0;i<op.size;++i) a[i]={&nodes[op.child[i]].raw,op.into[i]};
        State s;
        if (transfer(policy,a.data(),op.size,op.tetra,op.edges,false,s)) {++passed;accept(n,s,op);}
    }
    void combine(int n,Op& op,std::array<int,3> sizes,int i=0) {
        if (i==op.size) {
            for (int es=0;es<(op.tetra?8:1) && !found && !limited;++es) {
                op.edges=es;offer(n,op);
            }
            return;
        }
        for (int id:level[sizes[i]]) {
            // A successful result may reallocate nodes.
            const auto perms=nodes[id].permutations;
            for (const Face& p:perms) {
                op.child[i]=id;
                for (int j=0;j<3;++j)
                    op.into[i][j]=(op.tetra?faces[i]:outer)[p[j]];
                combine(n,op,sizes,i+1);
                if (limited||found) return;
            }
        }
    }
    void run() {
        level.resize(maxOrder+1);
        auto start=std::clock();
        std::cout<<"interior\tstates_added\tcumulative_attempts\n";
        for (int n=1;n<=maxOrder && !found && !limited;++n) {
            Op t{true,0,0};
            if (n==1) combine(n,t,{});
            if (n>1) {
                t.size=1; combine(n,t,{n-1});
                if (linear && !found && !limited) {
                    // Consecutive separators of a size-four path bag can be
                    // identical. Its fourth vertex then appears in this bag
                    // alone and, by minimum degree, attaches to all three.
                    Op same{false,2,0};
                    combine(n,same,{1,n-1});
                }
            }
            if (!linear) {
                t.size=2;
                for (int a=1;2*a<=n-1 && !found&&!limited;++a)
                    combine(n,t,{a,n-1-a});
                t.size=3;
                for (int a=1;3*a<=n-1 && !found&&!limited;++a)
                    for (int b=a;a+2*b<=n-1 && !found&&!limited;++b)
                        combine(n,t,{a,b,n-1-a-b});
                Op j{false,2,0};
                for (int a=1;2*a<=n && !found&&!limited;++a)
                    combine(n,j,{a,n-a});
            }
            std::cout<<n<<'\t'<<level[n].size()<<'\t'<<attempts<<'\n';
            if (linear && level[n].empty() && !limited) break;
            // No new nonempty productions remain if even a new three-child
            // node with the largest previously reached size would fit by now.
            if (!linear && !limited && !found) {
                int last=n;while(last && level[last].empty()) --last;
                if (n>=3*last+1) break;
            }
            if (n==maxOrder && !found) limited=true;
        }
        if (nodes.size()<=200) {
            std::ofstream templates(name+".templates");
            for (int i=0;i<(int)nodes.size();++i) {
                int fresh=3; std::vector<std::pair<int,int>> e;
                materialize(i,outer,fresh,e);
                templates<<i<<' '<<fresh<<' '<<e.size();
                for (auto [a,b]:e) templates<<' '<<a<<' '<<b;
                templates<<'\n';
            }
        }
        struct rusage r{};getrusage(RUSAGE_SELF,&r);
        std::cout<<"found "<<found<<" limited "<<limited<<" states "<<nodes.size()
                 <<" candidates "<<attempts<<" passed "<<passed<<" cpu_s "
                 <<double(std::clock()-start)/CLOCKS_PER_SEC<<" peak_rss_native "<<r.ru_maxrss<<'\n';
    }
};
int main(int argc,char** argv) {
    if (argc!=7) return 2;
    std::string target=argv[2];
    int q=target=="girth"?4:std::stoi(target);
    Mask forbid=0;
    if (target=="girth") forbid=(1ull<<3)|(1ull<<4);
    else for(int j=4;j<=q;j*=2) forbid|=1ull<<j;
    Search search{{forbid,q,std::string(argv[3])=="cubic"},std::string(argv[1])=="linear",
                  argv[6],std::stoi(argv[4]),std::stoll(argv[5])};
    search.run();
}
