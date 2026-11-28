// Symbolic companion to the literal-graph four-boundary search. Unlike a
// terminal-pair distance table, the matching here preserves two simultaneous
// disjoint paths and their total length even after gluing overlapping bags.
#define R6_EMBED_FOUR_BOUNDARY
#include "r6_four_boundary.cpp"
#include <numeric>

namespace {
struct Forest{
    int internal=0;
    std::array<int,5> to{-1,-1,-1,-1,-1};
    auto operator<=>(const Forest&)const=default;
    void link(int a,int b){to[a]=b;to[b]=a;}
};
struct Bag{
    std::array<Bits,111> lengths{};
    std::array<int,5> degrees{};
    std::vector<int> active;
    void add(int shape,Bits weights){
        if(!weights)return;
        if(!lengths[shape])active.push_back(shape);
        lengths[shape]|=weights;
    }
};
struct Recipe{bool parallel=false;int mask=0;std::vector<std::pair<int,Perm>> children;};
struct Symbolic:Search{
    using Search::Search;
    std::vector<Forest> shapes;
    std::map<Forest,int> ids;
    std::array<std::array<int,111>,111> glue{};
    std::array<Forest,27> standard;
    std::array<std::array<std::array<int,27>,24>,5> mapped;
    std::array<int,111> project{};
    std::array<std::array<int,5>,5> edgeId;
    std::vector<Recipe> recipes;
    bool dominance=false;
    struct Retained{State state;int weight;};
    std::array<std::vector<Retained>,4> candidates;
    std::map<State,int> rejected;
    long long dominated=0,joins=0,kernelLoops=0;
    static int weight(const State& s){
        int w=0;for(auto m:s.paths)w+=std::popcount(m);return w;
    }
    bool replaceable(const State& s,int maxWeight) const {
        for(const auto& v:candidates[apex?s.degree[3]:0]){
            if(v.weight>maxWeight)continue;
            auto& t=v.state;bool good=true;
            for(int i=0;i<4;i++)if(t.degree[i]<s.degree[i]){good=false;break;}
            if(!good)continue;
            for(int i=0;i<27;i++)if(t.paths[i]&~s.paths[i]){good=false;break;}
            if(good)return true;
        }
        return false;
    }
    Bits keep=0;
    void makeShapes(){
        auto add=[&](Forest f){
            if(ids.contains(f))return;
            int i=shapes.size();ids.emplace(f,i);shapes.push_back(f);
        };
        add({});
        for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)
            for(int s=0;s<32;s++)if(!(s&(bit(a)|bit(b)))){
                Forest f;f.link(a,b);f.internal=s;add(f);
                for(int c=0;c<5;c++)for(int d=c+1;d<5;d++)
                    if(!((bit(a)|bit(b)|s)&(bit(c)|bit(d)))){
                        auto g=f;g.link(c,d);add(g);
                    }
            }
        if(shapes.size()!=111)throw std::logic_error("shape count");
        for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)for(int s=0;s<16;s++)if(!(s&(bit(a)|bit(b)))){
            auto& f=standard[pathId[a][b][s]];f.link(a,b);f.internal=s;
        }
        for(int b=1;b<4;b++){
            auto& f=standard[23+b];f.link(0,b);int other=15^1^(1<<b),c=first(other);
            f.link(c,first(other&(other-1)));
        }
        project.fill(-1);project[0]=-2;
        for(int i=0;i<111;i++){
            auto f=shapes[i];if(f.to[4]>=0)continue;
            f.internal&=15;
            for(int j=0;j<27;j++)if(standard[j]==f)project[i]=j;
        }
        for(int s=0;s<5;s++){
            Perm faceLabels=s==4?identity:face(s);
            for(int k=0;k<(int)permutations.size();k++){
                Perm perm;for(int a=0;a<4;a++)perm[a]=faceLabels[permutations[k].p[a]];
                for(int i=0;i<27;i++){
                    Forest f;
                    for(int a=0;a<4;a++){
                        if(standard[i].internal&bit(a))f.internal|=1<<perm[a];
                        if(standard[i].to[a]>a)f.link(perm[a],perm[standard[i].to[a]]);
                    }
                    mapped[s][k][i]=ids.at(f);
                }
            }
        }
        for(int a=0;a<5;a++)for(int b=0;b<5;b++)if(a!=b){
            Forest f;f.link(a,b);edgeId[a][b]=ids.at(f);
        }
        for(int i=0;i<111;i++)for(int j=0;j<111;j++)glue[i][j]=compose(shapes[i],shapes[j]);
        keep=bit(largest)-1;
    }
    int compose(const Forest& a,const Forest& b)const{
        int parent[5]={0,1,2,3,4},degree[5]{},cycles=0;
        auto root=[&](int x){while(parent[x]!=x)x=parent[x];return x;};
        Forest out;out.internal=a.internal|b.internal;
        for(int v=0;v<5;v++){
            degree[v]=int(a.to[v]>=0)+int(b.to[v]>=0);
            if(((a.internal&b.internal)&bit(v)) || ((out.internal&bit(v))&&degree[v]))return -1;
            if(degree[v]==2)out.internal|=1<<v;
        }
        for(const Forest* f:{&a,&b})for(int v=0;v<5;v++)if(f->to[v]>v){
            int x=root(v),y=root(f->to[v]);if(x==y)++cycles;else parent[y]=x;
        }
        for(int v=0;v<5;v++)if(degree[v]==1){
            if(cycles)return -1;
            for(int u=v+1;u<5;u++)if(degree[u]==1&&root(v)==root(u))out.link(v,u);
        }
        if(cycles)return cycles==1?-2:-1;
        return ids.at(out);
    }
    Bits sums(Bits a,Bits b)const{
        Bits sums=0;while(a){sums|=b<<first(a);a&=a-1;}return sums;
    }
    bool merge(const Bag& a,const Bag& b,Bag& out){
        ++joins;
        kernelLoops+=a.active.size()*b.active.size();
        if(kernelLoops>maxVisits)throw Limit("shape_products");
        for(int i=0;i<5;i++)out.degrees[i]=std::min(3,a.degrees[i]+b.degrees[i]);
        if(apex && a.degrees[3]+b.degrees[3]>3)return false;
        for(int u:a.active)for(int v:b.active){
            int h=glue[u][v];if(h==-1)continue;
            Bits z=sums(a.lengths[u],b.lengths[v]);
            if(h==-2){if(z&forbidden)return false;}
            else out.add(h,z&keep);
        }
        return true;
    }
    bool addEdge(Bag& a,int i,int j){
        if(apex && ((i==3||j==3) && a.degrees[3]==3))return false;
        Bag edge;edge.add(0,1);edge.add(edgeId[i][j],2);edge.degrees[i]=edge.degrees[j]=1;
        Bag out;if(!merge(a,edge,out))return false;
        a=std::move(out);return true;
    }
    Bag lift(const Placed& child)const{
        Bag b;b.add(0,1);
        const auto& s=nodes[child.id].raw;
        for(int i=0;i<4;i++)b.degrees[child.labels[i]]=s.degree[i];
        for(int i=0;i<27;i++)b.add(mapped[child.face][child.variant][i],s.paths[i]);
        return b;
    }
    void saveRecipe(int idx,int mask){
        std::vector<std::pair<int,int>> edges;int fresh=4;
        auto reconstruct=[&](auto&& self,int id,Perm outer)->void{
            if(!id)return;
            const auto& r=recipes[id];int v=r.parallel?-1:fresh++;
            for(auto [child,map]:r.children){
                Perm q;for(int j=0;j<4;j++)q[j]=map[j]==4?v:outer[map[j]];
                self(self,child,q);
            }
            if(!r.parallel)for(int j=0;j<4;j++)if(r.mask>>j&1)edges.emplace_back(v,outer[j]);
        };
        reconstruct(reconstruct,idx,identity);
        int m=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,m++)if(mask>>m&1)edges.emplace_back(i,j);
        std::ofstream file(prefix+".edges");file<<fresh<<" "<<edges.size()<<"\n";
        for(auto [a,b]:edges)file<<a<<" "<<b<<"\n";
        std::ofstream order(prefix+".order");
        for(int i=fresh-1;i>=0;i--)if(!apex||i!=3)order<<i<<" ";
        order<<"\n";
    }
    void accept(const State& raw,int cost,const Recipe& r){
        ++passed;
        State key=raw;for(auto& v:permutations)key=std::min(key,relabel(raw,v));
        if(catalog.contains(key))return;
        const int w=dominance?weight(raw):0;
        if(dominance && (rejected.contains(key)||replaceable(key,w))){
            ++dominated;
            if(rejected.size()<25000)rejected.emplace(key,cost);
            return;
        }
        if((int)nodes.size()>=maxStates)throw Limit("states");
        int idx=nodes.size();catalog.emplace(key,idx);
        Node node{{},raw,{},{}};
        for(int i=0;i<24;i++)for(Bits a=raw.paths[i];a;a&=a-1)node.badPartner[i]|=forbidden>>first(a);
        std::vector<State> unique;
        for(int k=0;k<(int)permutations.size();k++){
            auto v=relabel(raw,permutations[k]);
            if(std::find(unique.begin(),unique.end(),v)==unique.end()){
                unique.push_back(v);node.variants.push_back(k);
            }
        }
        if(dominance)for(const auto& v:unique)candidates[apex?v.degree[3]:0].push_back({v,w});
        exactPartner(node);nodes.push_back(node);recipes.push_back(r);layers[cost].push_back(idx);
        const auto base=lift(place(idx,0,4));
        for(int mask=0;mask<64;mask++){
            auto degrees=base.degrees;int z=0;
            for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,z++)if(mask>>z&1){degrees[i]++;degrees[j]++;}
            if(*std::min_element(degrees.begin(),degrees.begin()+4)<3||(apex&&degrees[3]!=3))continue;
            ++rootTests;Bag b=base;bool ok=true;z=0;
            for(int i=0;i<4&&ok;i++)for(int j=i+1;j<4&&ok;j++,z++)if(mask>>z&1)ok=addEdge(b,i,j);
            if(ok){found=true;saveRecipe(idx,mask);return;}
        }
    }
    void seed(){makeShapes();accept({},0,{});}
    void propose(int cost,bool parallel,const std::vector<int>& sizes){
        std::array<Placed,4> history;
        Recipe r{parallel,0,{}};
        auto take=[&](auto&& self,int slot,const Bag& b)->void{
            if(slot==(int)sizes.size()){
                for(int mask=0;mask<(parallel?1:16)&&!found;mask++){
                    if(++attempts>maxAttempts)throw Limit("operations");
                    if(!parallel && b.degrees[4]+std::popcount(unsigned(mask))<3)continue;
                    Bag done=b;bool ok=true;
                    for(int j=0;j<4&&ok;j++)if(mask>>j&1)ok=addEdge(done,j,4);
                    if(!ok)continue;
                    State state;std::copy_n(done.degrees.begin(),4,state.degree.begin());
                    for(int j:done.active)if(project[j]>=0)state.paths[project[j]]|=done.lengths[j];
                    r.mask=mask;accept(state,cost,r);
                }
                return;
            }
            int side=parallel?4:slot;
            auto append=[&](int idx,int k){
                if(++tupleTests>maxAttempts*40)throw Limit("child_tuples");
                history[slot]=place(idx,k,side);
                if(apex && b.degrees[3]+nodes[idx].raw.degree[3]>3)return;
                for(int i=1;i<slot;i++)if(incompatible(history[i],history[slot]))return;
                auto child=lift(history[slot]);Bag joined;
                if(!merge(b,child,joined))return;
                r.children.emplace_back(idx,history[slot].labels);
                self(self,slot+1,joined);r.children.pop_back();
            };
            if(slot){
                auto options=compatibleOptions(history[0],sizes[slot],side);
                for(int v:options){append(v/24,v%24);if(found)return;}
            }else for(int idx:layers[sizes[0]]){
                auto vars=nodes[idx].variants;
                for(auto k:vars){append(idx,k);if(found)return;}
            }
        };
        Bag empty;empty.add(0,1);take(take,0,empty);
    }
};
}
#ifndef R6_EMBED_SYMBOLIC
int main(int argc,char** argv){
    if(argc!=8&&argc!=9)return 2;
    std::string arg=argv[2];int limit=std::stoi(arg.substr(1));if(limit<4||limit>32)return 2;
    Bits f=0;if(arg[0]=='g')for(int d=3;d<=limit;d++)f|=bit(d);
    else if(arg[0]=='t')f=bit(3)|bit(4)|bit(8);
    else for(int d=4;d<=limit;d*=2)f|=bit(d);
    int cost=std::stoi(argv[3]);if(cost<1||cost>180)return 2;
    Symbolic s; s.apex=std::string(argv[1])=="apex";s.forbidden=f;s.largest=limit;s.ordLimit=cost;
    s.maxStates=std::stoi(argv[4]);s.maxAttempts=std::stoll(argv[5]);s.maxVisits=std::stoll(argv[6]);s.prefix=argv[7];
    s.dominance=argc==9&&std::string(argv[8])=="dom";s.runAs(s);
    std::cout<<"bag_merges "<<s.joins<<" dominated "<<s.dominated<<" shape_products "<<s.kernelLoops<<"\n";
}
#endif
