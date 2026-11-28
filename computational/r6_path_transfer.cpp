// Exact pathwidth-three/four linear transfers. All edge choices are owned at forgetting.
// Compile with c++ -O3 -std=c++17; arguments: width, largest forbidden power, state limit.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <sys/resource.h>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;
using Pair=pair<int,int>;
using Perm=array<int,4>;
constexpr int MAX=28;
struct Shape{vector<Pair> arcs; int used;};
struct Entry {int src, dst, shift;};
struct Row{vector<Entry> out, cycles;};
struct State{
    array<U,MAX> f{};
    array<unsigned char,4> d{};
    bool operator==(const State& b)const{return d==b.d&&f==b.f;}
    bool operator<(const State& b)const{return d<b.d || (d==b.d&&f<b.f);}
};
struct Hasher{size_t operator()(const State& a)const{
    uint64_t h=1469598103934665603ull;
    for(auto v:a.d) h=(h^v)*1099511628211ull;
    for(auto v:a.f) h=(h^v)*1099511628211ull;
    return size_t(h);
}};
const int cycle=-1, invalid=-2;
int w,bound;
U targets,keep;
vector<Pair> edges;
vector<Shape> shapes;
vector<Perm> perms;
vector<array<int,MAX>> acts;
Row transitions[5][16], finalRows[64];
vector<array<int,4>> finalDegrees;
int shape(vector<Pair> arcs,int used){
    for(auto& e:arcs) if(e.first>e.second) swap(e.first,e.second);
    sort(arcs.begin(),arcs.end());
    for(int i=0;i<int(shapes.size());i++) if(shapes[i].used==used&&shapes[i].arcs==arcs) return i;
    assert(false);return invalid;
}
int relabel(int k,const Perm& p){
    const auto& s=shapes[k];vector<Pair> arcs;
    for(auto [a,b]:s.arcs)arcs.emplace_back(p[a],p[b]);
    int used=0;for(int i=0;i<w;++i)if((s.used>>i)&1)used|=1<<p[i];
    return shape(arcs,used);
}
// Glue a single realized forest to distinct selected new edges. Each edge of the
// abstract multigraph represents a simple path with fresh interior in the old piece.
int merge(int k,int omit,const vector<Pair>& extra,bool project){
    const auto& s=shapes[k];
    auto label=[&](int a){return a==omit?w:a;};
    int inner=0,degree[5]{},mat[5][5]{};
    for(int i=0;i<w;i++)if(s.used>>i&1)inner |=1<<label(i);
    auto add=[&](int a,int b){if((inner>>a&1)||(inner>>b&1))return false;
        if(++degree[a]>2||++degree[b]>2)return false;
        ++mat[a][b];++mat[b][a];return true;};
    for(auto [a,b]:s.arcs)if(!add(label(a),label(b)))return invalid;
    for(auto [a,b]:extra)if(!add(a,b))return invalid;
    int seen=0,closed=0;vector<Pair> ends;
    for(int i=0;i<=w;i++)if(degree[i]&&!(seen>>i&1)){
        int count=0,stack[5]={i},sz=1,ep[2];seen|=1<<i;
        while(sz){
            int u=stack[--sz];if(degree[u]==1){assert(count<2);ep[count++]=u;}else inner|=1<<u;
            for(int j=0;j<=w;j++)if(mat[u][j]&&!(seen>>j&1)){seen|=1<<j;stack[sz++]=j;}
        }
        if(count==0)closed++;
        else{assert(count==2);ends.emplace_back(ep[0],ep[1]);}
    }
    if(closed)return closed==1&&ends.empty()?cycle:invalid;
    if(!project)return invalid;
    if(degree[w]==1)return invalid;
    return shape(ends,inner&((1<<w)-1));
}
void init(){
    shapes.push_back({{},0});
    for(int a=0;a<w;++a)for(int b=a+1;b<w;++b){
        edges.emplace_back(a,b);
        for(int u=0;u<(1<<w);++u)
            if(!(u&((1<<a)|(1<<b))))shapes.push_back({{{a,b}},u});
    }
    if(w==4)for(int b=1;b<=3;b++){vector<int> r;
        for(int i=1;i<=3;i++)if(i!=b)r.push_back(i);
        shapes.push_back({{{0,b},{r[0],r[1]}},0});
    }
    Perm p{0,1,2,3};
    do{perms.push_back(p);array<int,MAX> a{};for(int i=0;i<int(shapes.size());i++)a[i]=relabel(i,p);acts.push_back(a);}
    while(next_permutation(p.begin(),p.begin()+w));
    for(int omit=0;omit<=w;++omit)for(int e=0;e<(1<<w);e++){
        Row& r=transitions[omit][e];
        for(int sub=e;;sub=(sub-1)&e){
            if(__builtin_popcount(unsigned(sub))<=2){
                vector<Pair> xs;for(int v=0;v<w;++v)if(sub>>v&1)xs.emplace_back(v,w);
                for(int k=0;k<int(shapes.size());k++){
                    int out=merge(k,omit,xs,true);
                    if(out==cycle)r.cycles.push_back({k,out,int(xs.size())});
                    else if(out>=0)r.out.push_back({k,out,int(xs.size())});
                }
            }
            if(!sub)break;
        }
    }
    for(int e=0;e<(1<<int(edges.size()));++e){
        Row& r=finalRows[e];array<int,4>d{};
        for(int k=0;k<int(edges.size());++k)if(e>>k&1){d[edges[k].first]++;d[edges[k].second]++;}
        finalDegrees.push_back(d);
        for(int sub=e;;sub=(sub-1)&e){
            vector<Pair> xs;for(int k=0;k<int(edges.size());k++)if(sub>>k&1)xs.push_back(edges[k]);
            for(int k=0;k<int(shapes.size());k++)if(merge(k,5,xs,false)==cycle)r.cycles.push_back({k,cycle,int(xs.size())});
            if(!sub)break;
        }
    }
}
State canon(const State& s,int& arg){
    State out=s;arg=0;
    for(int m=1;m<int(perms.size());m++){State t;
        for(int i=0;i<w;i++)t.d[perms[m][i]]=s.d[i];
        if(out.d<t.d)continue;
        for(int k=0;k<int(shapes.size());k++)t.f[acts[m][k]]=s.f[k];
        if(t<out){out=t;arg=m;}
    }
    return out;
}
bool bad(const Row& r,const State& s){
    for(auto a:r.cycles)if((s.f[a.src]<<a.shift)&targets)return true;
    return false;
}
struct Trace{int from,i,e,perm,depth;};
size_t rss(){
    rusage r{};getrusage(RUSAGE_SELF,&r);
#ifdef __APPLE__
    return size_t(r.ru_maxrss);
#else
    return size_t(r.ru_maxrss)*1024;
#endif
}
int main(int argc,char** argv){
    if(argc<4||argc>5)return 2;
    int leafDepth=argc==5?atoi(argv[4]):-1;
    w=atoi(argv[1]);bound=atoi(argv[2]);
    int limit=atoi(argv[3]);
    if(w<3||w>4||(bound!=4&&bound!=8&&bound!=16)||limit<1||limit>350000)return 2;
    keep=(U(1)<<(bound+1))-1;targets=0;
    for(int t=4;t<=bound;t*=2)targets|=U(1)<<t;
    init();State start;start.f[0]=1;
    vector<State> states{start};vector<Trace> trail{{-1,0,0,0,0}};unordered_map<State,int,Hasher> index{{start,0}};
    uint64_t tested=0,pass=0,roots=0; int prev=-1;
    auto accepting=[&](const State& s) {
        for(int e=0;e<int(finalDegrees.size());e++){
            bool ok=true;for(int j=0;j<w;j++)if(s.d[j]+finalDegrees[e][j]<3)ok=false;
            if(!ok)continue;++roots;if(!bad(finalRows[e],s))return e;
        }
        return -1;
    };
    auto witness=[&](int a,int e){
        vector<Trace> tr;for(int at=a;trail[at].from>=0;at=trail[at].from)tr.push_back(trail[at]);
        reverse(tr.begin(),tr.end());cout<<"WITNESS order "<<w+tr.size()<<" root "<<e<<" stages "<<tr.size()<<endl;
        for(auto t:tr){cout<<"STEP "<<t.i<<" "<<t.e;for(int h=0;h<w;h++)cout<<" "<<perms[t.perm][h];cout<<"\n";}
        cout<<"states_stored_before_accept "<<states.size()<<" peak_bytes "<<rss()<<endl;
    };
    for(int a=0;a<int(states.size());a++){
        State s=states[a];int depth=trail[a].depth;
        if(depth!=prev){cout<<"depth "<<depth<<" first "<<a<<" discovered "<<states.size()<<endl;prev=depth;}
        int root=accepting(s);if(root>=0){witness(a,root);return 0;}
        for(int i=0;i<=w;i++)for(int e=0;e<(1<<w);e++){
            ++tested;int d=i<w?s.d[i]:0;
            if(d+__builtin_popcount(unsigned(e))<3)continue;
            const auto& r=transitions[i][e];if(bad(r,s))continue;
            State t;for(int j=0;j<w;j++)t.d[j]=min(3,(j==i?0:s.d[j])+(e>>j&1));
            for(auto z:r.out)t.f[z.dst]|=(s.f[z.src]<<z.shift)&keep;
            int perm;t=canon(t,perm);pass++;
            if(depth+1==leafDepth){
                int end=accepting(t);if(end>=0){trail.push_back({a,i,e,perm,depth+1});witness(trail.size()-1,end);return 0;}
                continue;
            }
            if(index.find(t)!=index.end())continue;
            if(int(states.size())==limit){cout<<"CAPPED states "<<limit<<" at depth "<<depth<<" peak_bytes "<<rss()<<endl;return 0;}
            int id=int(states.size());index.emplace(t,id);states.push_back(t);trail.push_back({a,i,e,perm,depth+1});
        }
    }
    cout<<(leafDepth>=0?"DEPTH_BOUNDED states ":"CLOSED states ")<<states.size()<<" attempted "<<tested<<" allowed "<<pass<<" eligible_roots "<<roots
        <<" peak_bytes "<<rss()<<endl;
}
