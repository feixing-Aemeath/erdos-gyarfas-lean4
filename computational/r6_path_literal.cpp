// Literal independent pathwidth closure. Emit an isomorphism, simple cycle, or degree witness per case.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#include <sys/resource.h>
using namespace std;
using Word=uint64_t;
int width, target;
struct Graph {
    array<Word,52> adj{};
    int n=0;
};
int bits(Word x) {return __builtin_popcountll(x);}
int first(Word x) {return __builtin_ctzll(x);}
void edge(Graph& g,int a,int b) {
    assert(a!=b && !(g.adj[a] & (Word(1)<<b)));
    g.adj[a]|=Word(1)<<b;g.adj[b]|=Word(1)<<a;
}
array<int,16> witness{};
int extend(const Graph& g,int start,int v,Word used,int length) {
    witness[length-1]=v;
    if((length==4||length==8||(length==16 && target==16)) && (g.adj[v] & (Word(1)<<start))) return length;
    if(length>=target) return 0;
    Word ns=g.adj[v] & ~used & (~Word(0)<<(start+1));
    while(ns) {
        int w=first(ns);ns &= ns-1;
        int k=extend(g,start,w,used|(Word(1)<<w),length+1);
        if(k) return k;
    }
    return 0;
}
int forbidden(const Graph& g,int startLimit) {
    // Internal vertices have indices above the boundary. When gluing two
    // already-checked parts, a new cycle has its smallest vertex in the bag.
    for(int s=0;s<startLimit;++s){
        int k=extend(g,s,s,Word(1)<<s,1);
        if(k) return k;
    }
    return 0;
}
bool iso(const Graph& a,const Graph& b,int boundary=3,array<int,52>* ren=nullptr) {
    if(a.n!=b.n) return false;
    array<int,52> image;image.fill(-1);
    array<Word,52> allowed{};
    for(int v=0;v<a.n;++v){
        for(int w=0;w<b.n;++w) if(bits(a.adj[v])==bits(b.adj[w]) && ((v<boundary)==(w<boundary)))
            allowed[v]|=Word(1)<<w;
        if(!allowed[v]) return false;
    }
    auto visit=[&](auto&& self,Word used)->bool{
        int best=-1;Word candidates=0;
        for(int v=0;v<a.n;++v) if(image[v]<0) {
            Word c=allowed[v] & ~used;
            for(int u=0;u<a.n && c;++u) if(image[u]>=0){
                if(a.adj[v] & (Word(1)<<u)) c &= b.adj[image[u]];
                else c &= ~b.adj[image[u]];
            }
            if(!c) return false;
            if(best<0 || bits(c)<bits(candidates)){best=v;candidates=c;}
        }
        if(best<0) return true;
        while(candidates){
            int w=first(candidates);candidates &= candidates-1;
            image[best]=w;
            if(self(self,used|(Word(1)<<w))) return true;
        }
        image[best]=-1;return false;
    };
    bool ok=visit(visit,0);
    if(ok && ren) *ren=image;
    return ok;
}

Graph step(const Graph& old,int omit,int mask){
    Graph g; g.n=old.n+1;assert(g.n<=52);
    auto map=[&](int i){return i<width?(i==omit?width:i):i+1;};
    for(int i=0;i<old.n;i++){Word row=old.adj[i]&(~Word(0)<<(i+1));
        while(row){int j=first(row);row&=row-1;edge(g,map(i),map(j));}}
    for(int i=0;i<width;i++)if(mask>>i&1)edge(g,i,width);
    return g;
}
Graph finish(Graph g,int mask){
    int j=0;for(int a=0;a<width;a++)for(int b=a+1;b<width;b++,j++)if(mask>>j&1)edge(g,a,b);
    return g;
}
int main(int argc,char** argv){
    if(argc<3||argc>4)return 2;
    width=atoi(argv[1]);target=atoi(argv[2]);
    if(width<3||width>4||(target!=8&&target!=16))return 2;
    bool output=argc==4 && string(argv[3])=="emit";
    Graph empty;empty.n=width;vector<Graph> table{empty};
    uint64_t cycles=0,low=0,ok=0,roots=0;
    auto cert=[&](const char* type,int s,int j,const Graph& g,int missing,bool final){
        if(output)cout<<"CELL "<<type<<" "<<s<<" "<<j<<" ";
        if(missing>=0){if(output)cout<<"D "<<missing<<"\n";++low;return;}
        if(final)++roots;
        int length=forbidden(g,g.n);
        if(length){if(output){cout<<"C";for(int i=0;i<length;++i)cout<<" "<<witness[i];cout<<"\n";}++cycles;return;}
        if(final){cerr<<"accepting completed graph"<<endl;exit(1);}
        int id=0;array<int,52> ren{};
        while(id<int(table.size())&&!iso(table[id],g,width,&ren))++id;
        if(id==int(table.size())){
            if(id>=5000){cerr<<"Literal catalogue exceeded 5000 states"<<endl;exit(2);}
            table.push_back(g);for(int i=0;i<g.n;i++)ren[i]=i;}
        ++ok;if(output){cout<<"I "<<id;for(int i=0;i<g.n;i++)cout<<" "<<ren[i];cout<<"\n";}
    };
    for(int s=0;s<int(table.size());s++){
        Graph from=table[s];
        if(output){cout<<"MODEL "<<s;for(int x=0;x<from.n;x++)cout<<" "<<from.adj[x];cout<<"\n";}
        for(int i=0;i<=width;i++)for(int mask=0;mask<(1<<width);mask++){
            Graph g=step(from,i,mask);cert("S",s,i*(1<<width)+mask,g,bits(g.adj[width])>=3?-1:width,false);
        }
        for(int mask=0;mask<(1<<(width*(width-1)/2));mask++){
            Graph g=finish(from,mask);int lo=-1;for(int i=0;i<width;i++)if(bits(g.adj[i])<3){lo=i;break;}
            cert("F",s,mask,g,lo,true);
        }
    }
    rusage r{};getrusage(RUSAGE_SELF,&r);
#ifdef __APPLE__
    auto peak=r.ru_maxrss;
#else
    auto peak=r.ru_maxrss*1024;
#endif
    cout<<"SUMMARY states "<<table.size()<<" max_order "<<table.back().n<<" cycles "<<cycles<<" low "<<low
        <<" surviving_steps "<<ok<<" eligible_roots "<<roots<<" peak_bytes "<<peak<<endl;
}