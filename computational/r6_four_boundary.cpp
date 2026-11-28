// Four named terminals. Concrete representatives, exact path-forest summaries.
// The apex mode fixes terminal 3 and caps its degree at three in every piece.
#include "r4_direct_heap.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <deque>
#include <memory>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
#include <sys/resource.h>

namespace {
using Bits=std::uint64_t;
using Perm=std::array<int,4>;
constexpr Perm identity{0,1,2,3};
constexpr Bits bit(int i){return Bits(1)<<i;}
int first(Bits x){return std::countr_zero(x);}
struct Graph{
    int n=4;
    std::array<Bits,64> adj{};
    void edge(int u,int v){adj[u]|=bit(v);adj[v]|=bit(u);}
};
struct State{
    std::array<unsigned char,4> degree{};
    std::array<std::uint32_t,27> paths{};
    auto operator<=>(const State&)const=default;
};
struct Variant{Perm p;std::array<int,27> shape;};
struct Node{std::shared_ptr<Graph> g;State raw;std::array<std::uint32_t,24> badPartner{};std::vector<int> variants;std::array<int,48> trace{};};
struct Limit : std::runtime_error {using std::runtime_error::runtime_error;};
struct Search{
    bool apex;
    Bits forbidden;
    int largest,ordLimit,maxStates;
    long long maxAttempts,maxVisits;
    std::string prefix;
    long long attempts=0,visits=0,passed=0,rootTests=0,tupleTests=0;
    struct Cached {std::uint64_t key=0;bool reject=false;};
    std::vector<Cached> pairCache;
    struct Choices{std::uint64_t key=0;std::vector<int> items;};
    std::vector<Choices> choiceCache;
    long long individualPairTests=0;
    bool found=false,closed=false;
    std::string limit="none";
    std::map<State,int> catalog;
    std::deque<Node> nodes;
    std::vector<std::vector<int>> layers;
    std::vector<Variant> permutations;
    using Trace=std::array<std::uint32_t,6>;
    struct TraceInfo {Trace paths{}, clash{};};
    std::map<Trace,int> traces;
    std::deque<TraceInfo> traceInfo;
    std::array<std::array<std::array<int,24>,24>,24> relative{};
    std::array<std::array<std::array<int,5>,24>,5> viewCode{};
    std::array<std::array<int,24>,48> projection{};
    int pathId[4][4][16]{};
    int matchingId[4][4]{};
    void init(){
        int id=0;
        for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)for(int s=0;s<16;s++){
            if(s&(bit(a)|bit(b)))continue;
            pathId[a][b][s]=pathId[b][a][s]=id++;
        }
        for(int b=1;b<4;b++){
            int rem=15^1^(1<<b);int x=first(rem),y=first(rem&(rem-1));
            matchingId[0][b]=matchingId[b][0]=matchingId[x][y]=matchingId[y][x]=23+b;
        }
        Perm p=identity;
        do{
            if(apex&&p[3]!=3)continue;
            Variant v{p,{}};
            for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)for(int s=0;s<16;s++){
                if(s&(bit(a)|bit(b)))continue;
                int t=0;for(int j=0;j<4;j++)if(s&(1<<j))t|=1<<p[j];
                v.shape[pathId[a][b][s]]=pathId[p[a]][p[b]][t];
            }
            for(int b=1;b<4;b++)v.shape[23+b]=matchingId[p[0]][p[b]];
            permutations.push_back(v);
        }while(std::next_permutation(p.begin(),p.end()));
    }
    void initTraces(){
        std::map<Perm,int> codes;
        for(int a=0;a<5;a++)for(int b=0;b<5;b++){
            if(a==b || (apex&&(a==3||b==3)))continue;
            auto fa=a==4?identity:face(a),fb=b==4?identity:face(b);
            std::vector<int> overlap;
            for(auto x:fa)if(std::find(fb.begin(),fb.end(),x)!=fb.end())overlap.push_back(x);
            std::sort(overlap.begin(),overlap.end());
            for(int k=0;k<(int)permutations.size();k++){
                Perm labels;for(int i=0;i<4;i++){
                    int physical=fa[permutations[k].p[i]];
                    auto ptr=std::find(overlap.begin(),overlap.end(),physical);
                    labels[i]=ptr==overlap.end()?-1:int(ptr-overlap.begin());
                }
                auto [it,created]=codes.emplace(labels,codes.size());
                if(it->second>=48)throw std::logic_error("trace projections");
                auto code=it->second;viewCode[a][k][b]=code;
                if(!created)continue;
                auto& route=projection[code];route.fill(-1);
                for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)
                    if(labels[i]>=0&&labels[j]>=0)for(int m=0;m<16;m++){
                        if(m&((1<<i)|(1<<j)))continue;
                        int inside=0;
                        for(int z=0;z<4;z++)if(labels[z]>=0&&(m&(1<<z)))inside|=1<<labels[z];
                        route[pathId[i][j][m]]=2*(3-labels[i]-labels[j])+(inside!=0);
                    }
            }
        }
    }
    void relativePermutations(){
        for(int i=0;i<(int)permutations.size();i++)for(int j=0;j<(int)permutations.size();j++)
            for(int a=0;a<24;a++)for(int b=0;b<24;b++)
                if(permutations[i].shape[a]==permutations[j].shape[b])relative[i][j][b]=a;
    }
    void exactPartner(Node& node) const {
        auto direct=node.badPartner;
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
            int free=15^(1<<i)^(1<<j);
            for(int r=free;;r=(r-1)&free){
                int avail=free^r;std::uint32_t bad=0;
                for(int l=avail;;l=(l-1)&avail){bad|=direct[pathId[i][j][l]];if(!l)break;}
                node.badPartner[pathId[i][j][r]]=bad;
                if(!r)break;
            }
        }
    }
    int getTrace(int idx,int code){
        int& slot=nodes[idx].trace[code];if(slot)return slot-1;
        Trace t{};
        for(int i=0;i<24;i++)if(projection[code][i]>=0)t[projection[code][i]]|=nodes[idx].raw.paths[i];
        auto [pos,fresh]=traces.emplace(t,traces.size());int id=pos->second;slot=id+1;
        if(fresh){
            TraceInfo info;info.paths=t;
            for(int j=0;j<6;j++){
                Bits options=j%2?t[j-1]:(t[j]|t[j+1]);
                for(;options;options&=options-1)info.clash[j]|=forbidden>>first(options);
            }
            traceInfo.push_back(info);
        }
        return id;
    }
    void tick(){if(++visits>maxVisits)throw Limit("dfs_visits");}
    bool badCycle(const Graph& g,int bag){
        // Every new cycle meets this bag. The old children have been checked.
        for(int a=0;a<bag;a++){
            Bits higher=~(bit(a+1)-1);
            auto search=[&](auto&& self,int u,Bits used,int d)->bool{
                tick();
                if((forbidden&bit(d)) && (g.adj[u]&bit(a)))return true;
                if(d>=largest)return false;
                for(Bits rest=g.adj[u]&higher&~used;rest;rest&=rest-1){
                    int v=first(rest);if(self(self,v,used|bit(v),d+1))return true;
                }
                return false;
            };
            if(search(search,a,bit(a),1))return true;
        }
        return false;
    }
    State summarize(const Graph& g){
        State s;
        for(int a=0;a<4;a++)s.degree[a]=std::min(3,std::popcount(g.adj[a]));
        for(int a=0;a<4;a++){
            auto walk=[&](auto&& self,int u,Bits used,int length)->void{
                tick();
                if(u<4 && a<u){
                    int mid=(used&15)^bit(a)^bit(u);
                    s.paths[pathId[a][u][mid]]|=bit(length);
                    if(a==0 && mid==0){
                        int rem=15^bit(a)^bit(u),x=first(rem),y=first(rem&(rem-1));
                        auto avoid=[&](auto&& recur,int v,Bits active,int d)->void{
                            tick();
                            if(v==y){s.paths[matchingId[0][u]]|=bit(length+d);return;}
                            if(length+d>=largest-1)return;
                            for(Bits w=g.adj[v]&~active;w;w&=w-1){
                                int z=first(w);recur(recur,z,active|bit(z),d+1);
                            }
                        };
                        avoid(avoid,x,used|bit(x),0);
                    }
                }
                if(length>=largest-1)return;
                for(Bits more=g.adj[u]&~used;more;more&=more-1){
                    int v=first(more);self(self,v,used|bit(v),length+1);
                }
            };
            walk(walk,a,bit(a),0);
        }
        return s;
    }
    State relabel(const State& s,const Variant& v){
        State result;
        for(int i=0;i<4;i++)result.degree[v.p[i]]=s.degree[i];
        for(int i=0;i<27;i++)result.paths[v.shape[i]]=s.paths[i];
        return result;
    }
    void save(const Graph& g){
        std::ofstream f(prefix+".edges");int m=0;
        for(int i=0;i<g.n;i++)m+=std::popcount(g.adj[i]);
        f<<g.n<<" "<<m/2<<"\n";
        for(int u=0;u<g.n;u++)for(int v=u+1;v<g.n;v++)if(g.adj[u]&bit(v))f<<u<<" "<<v<<"\n";
        // Child interiors have larger labels than parent and root terminal 3.
        // In apex mode omit vertex 3 when testing the width of G-3.
        std::ofstream o(prefix+".order");
        for(int i=g.n-1;i>=0;i--)if(!apex||i!=3)o<<i<<" ";
        o<<"\n";
    }
    void admit(Graph g,int cost){
        ++passed;
        State raw=summarize(g),key=raw;
        for(const auto& v:permutations)key=std::min(key,relabel(raw,v));
        if(catalog.contains(key))return;
        if((int)nodes.size()>=maxStates)throw Limit("states");
        int index=nodes.size();catalog.emplace(key,index);
        Node node{std::make_shared<Graph>(g),raw,{},{}};
        for(int i=0;i<24;i++)for(Bits lengths=raw.paths[i];lengths;lengths&=lengths-1)
            node.badPartner[i] |= forbidden>>first(lengths);
        std::vector<State> seen;
        for(int i=0;i<(int)permutations.size();i++){
            auto s=relabel(raw,permutations[i]);
            if(std::find(seen.begin(),seen.end(),s)!=seen.end())continue;
            seen.push_back(s);node.variants.push_back(i);
        }
        exactPartner(node);nodes.push_back(node);layers[cost].push_back(index);
        for(int bits=0;bits<64;bits++){
            Graph h=g;int e=0;
            for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,e++)if(bits>>e&1)h.edge(i,j);
            bool eligible=true;
            for(int i=0;i<4;i++)eligible&=std::popcount(h.adj[i])>=3;
            if(apex && std::popcount(h.adj[3])!=3)eligible=false;
            if(!eligible)continue;
            ++rootTests;if(badCycle(h,4))continue;
            found=true;save(h);return;
        }
    }
    Perm face(int i)const{
        if(apex && i==3)return identity; // the apex has no replacement face
        Perm f;int next=0;
        for(int v=0;v<4;v++)if(v!=i && (!apex||v!=3))f[next++]=v;
        f[next++]=4;if(apex)f[next]=3;
        return f;
    }
    void copyChild(Graph& g,const Node& node,const Perm& face,const Perm& p){
        std::array<int,64> map{};
        for(int j=0;j<4;j++)map[j]=face[p[j]];
        const auto& h=*node.g;
        for(int u=4;u<h.n;u++)map[u]=g.n++;
        for(int u=4;u<h.n;u++)for(Bits w=h.adj[u]&(bit(u)-1);w;w&=w-1)g.edge(map[u],map[first(w)]);
    }
    struct Placed{int id, variant, face; Perm labels;};
    bool incompatible(const Placed& a,const Placed& b){
        // Two disjoint-interior path witnesses between a shared pair form
        // a simple cycle whenever their used bag vertices are disjoint inside.
        if(a.face==b.face){
            auto& raw=nodes[b.id].raw.paths;auto& bad=nodes[a.id].badPartner;
            auto& rel=relative[a.variant][b.variant];
            for(int i=0;i<24;i++)if(raw[i]&bad[rel[i]])return true;
            return false;
        }
        int x=getTrace(a.id,viewCode[a.face][a.variant][b.face]);
        int y=getTrace(b.id,viewCode[b.face][b.variant][a.face]);
        if(x>y)std::swap(x,y);
        std::uint64_t key=(std::uint64_t(x+1)<<32)|std::uint32_t(y+1);
        std::uint64_t hash=key^(key>>31);hash*=0x9e3779b97f4a7c15ull;
        auto& entry=pairCache[(hash>>20)&(pairCache.size()-1)];
        if(entry.key==key)return entry.reject;
        ++individualPairTests;entry.key=key;entry.reject=false;
        for(int i=0;i<6;i++)if(traceInfo[x].clash[i]&traceInfo[y].paths[i])return entry.reject=true;
        return false;
    }
    Placed place(int id,int var,int side) const{
        Perm f=side==4?identity:face(side),out;
        for(int j=0;j<4;j++)out[j]=f[permutations[var].p[j]];
        return {id,var,side,out};
    }
    std::vector<int> compatibleOptions(const Placed& a,int size,int side){
        int view=a.face==side?a.id*24+a.variant:getTrace(a.id,viewCode[a.face][a.variant][side]);
        int rootDegree=apex?nodes[a.id].raw.degree[3]:0;
        std::uint64_t key=((std::uint64_t(view)*25+5*a.face+side)*4+rootDegree)*192+size+1;
        auto hash=key*0x9e3779b97f4a7c15ull;
        auto& entry=choiceCache[(hash^(hash>>31))&(choiceCache.size()-1)];
        if(entry.key!=key){
            entry.key=key;entry.items.clear();
            if(entry.items.capacity()>1024)std::vector<int>().swap(entry.items);
            for(int id:layers[size]){
                if(apex && nodes[a.id].raw.degree[3]+nodes[id].raw.degree[3]>3)continue;
                for(int var:nodes[id].variants){
                    auto b=place(id,var,side);
                    if(!incompatible(a,b))entry.items.push_back(id*24+var);
                }
            }
        }
        return entry.items;
    }
    std::map<std::array<int,3>,bool> sizePair;
    bool possiblePair(int left,int right,bool parallel){
        if(left>right)std::swap(left,right);
        std::array<int,3> key{left,right,int(parallel)};
        if(auto it=sizePair.find(key);it!=sizePair.end())return it->second;
        int src=parallel?4:0,dest=parallel?4:1;
        for(int id:layers[left])for(int k:nodes[id].variants){
            if(!compatibleOptions(place(id,k,src),right,dest).empty())return sizePair[key]=true;
        }
        return sizePair[key]=false;
    }
    bool sizesPossible(const std::vector<int>& sizes,bool parallel){
        for(int i=0;i<(int)sizes.size();i++)for(int j=i+1;j<(int)sizes.size();j++)
            if(!possiblePair(sizes[i],sizes[j],parallel))return false;
        return true;
    }
    void propose(int cost,bool parallel,const std::vector<int>& sizes){
        std::array<Placed,4> history;
        auto take=[&](auto&& self,int slot,Graph g)->void{
            if(slot==(int)sizes.size()){
                for(int m=0;m<(parallel?1:16)&&!found;m++){
                    if(++attempts>maxAttempts)throw Limit("operations");
                    Graph h=g;
                    if(!parallel){
                        for(int j=0;j<4;j++)if(m>>j&1)h.edge(j,4);
                        if(std::popcount(h.adj[4])<3)continue;
                    }
                    if(apex && std::popcount(h.adj[3])>3)continue;
                    if(!badCycle(h,parallel?4:5))admit(h,cost);
                }
                return;
            }
            int side=parallel?4:slot;
            Perm f=parallel?identity:face(slot);
            auto append=[&](int idx,int k){
                if(++tupleTests>maxAttempts*40)throw Limit("child_tuples");
                if(apex && std::popcount(g.adj[3])+nodes[idx].raw.degree[3]>3)return;
                history[slot]=place(idx,k,side);
                for(int i=1;i<slot;i++)if(incompatible(history[i],history[slot]))return;
                if(g.n+nodes[idx].g->n-4>62)throw Limit("materialized_order");
                Graph more=g;copyChild(more,nodes[idx],f,permutations[k].p);
                self(self,slot+1,more);
            };
            if(slot){
                auto good=compatibleOptions(history[0],sizes[slot],side);
                for(int code:good){append(code/24,code%24);if(found)return;}
            }else for(int idx:layers[sizes[0]]){
                const auto variants=nodes[idx].variants;
                for(int k:variants){append(idx,k);if(found)return;}
            }
        };
        Graph g;g.n=parallel?4:5;take(take,0,g);
    }
    template<class Impl> void runAs(Impl& impl){
        init();relativePermutations();initTraces();pairCache.resize(1<<18);choiceCache.resize(1<<16);auto start=std::clock();
        layers.resize(ordLimit+1);
        std::cout<<"interior new_states operations dfs_visits\n";
        // The empty quadruple can be closed directly (notably K4).
        try{
            impl.seed();
            int maxCost=0;
            for(int n=1;n<=ordLimit&&!found;n++){
                if(n==1)impl.propose(n,false,{});
                int arity=apex?3:4;
                for(int k=1;k<=arity && !found;k++){
                    std::vector<int> sizes;
                    auto split=[&](auto&& self,int left,int need,int lo)->void{
                        if(need==0){if(!left && sizesPossible(sizes,false))impl.propose(n,false,sizes);return;}
                        for(int s=lo;s*need<=left&&!found;s++){
                            if(layers[s].empty())continue;
                            sizes.push_back(s);self(self,left-s,need-1,s);sizes.pop_back();
                        }
                    };
                    split(split,n-1,k,1);
                }
                for(int l=1;2*l<=n&&!found;l++)if(!layers[l].empty()&&!layers[n-l].empty()&&possiblePair(l,n-l,true))impl.propose(n,true,{l,n-l});
                std::cout<<n<<" "<<layers[n].size()<<" "<<attempts<<" "<<visits<<std::endl;
                if(!layers[n].empty())maxCost=n;
                if(n>=arity*maxCost+1&&!found){closed=true;break;}
            }
            if(!found && !closed)limit="order";
        }catch(const Limit& stop){limit=stop.what();}catch(const std::bad_alloc&){limit="heap";}
        if(const char* output=std::getenv("R6_CATALOGUE")){
            std::vector<int> costs(nodes.size());
            for(int c=0;c<(int)layers.size();c++)for(int id:layers[c])costs[id]=c;
            std::ofstream table(output);
            table<<"cost degree0 degree1 degree2 degree3 paths_in_shape_order_hexadecimal\n";
            for(const auto& [state,id]:catalog){
                table<<std::dec<<costs[id];for(auto d:state.degree)table<<" "<<int(d);
                table<<std::hex;for(auto mask:state.paths)table<<" "<<mask;
                table<<"\n";
            }
        }
        rusage usage{};getrusage(RUSAGE_SELF,&usage);
        std::cout<<"found "<<found<<" closed "<<closed<<" limit "<<limit<<" states_including_empty "<<nodes.size()
                 <<" attempts "<<attempts<<" pair_tests "<<individualPairTests<<" child_tests "<<tupleTests<<" visits "<<visits<<" passed "<<passed<<" root_tests "<<rootTests
                 <<" cpu_s "<<double(std::clock()-start)/CLOCKS_PER_SEC<<" rss_native "<<usage.ru_maxrss<<"\n";
    }
    void seed(){admit(Graph{},0);}
    void run(){runAs(*this);}
};
}
#ifndef R6_EMBED_FOUR_BOUNDARY
int main(int argc,char** argv){
    if(argc!=8)return 2;
    std::string choice=argv[2];
    int cutoff=std::stoi(choice.substr(1));if(cutoff<4||cutoff>32)return 2;
    Bits forbidden=0;
    if(choice[0]=='g')for(int d=3;d<=cutoff;d++)forbidden|=bit(d);
    else if(choice[0]=='t')forbidden=bit(3)|bit(4)|bit(8);
    else for(int d=4;d<=cutoff;d*=2)forbidden|=bit(d);
    int cost=std::stoi(argv[3]);if(cost<1||cost>180)return 2;
    Search s{std::string(argv[1])=="apex",forbidden,cutoff,cost,std::stoi(argv[4]),std::stoll(argv[5]),std::stoll(argv[6]),argv[7]};
    s.run();
}
#endif
