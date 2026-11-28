// Minimum-order search using a centroid of the bipartite incidence tree of a
// 4-tree's 4-cliques and 5-cliques. Only pieces up to 2/3 of the interior
// order are needed. An entire 5-clique hosts up to five smaller pieces.
#define R6_EMBED_SYMBOLIC
#include "r6_four_symbolic.cpp"

namespace {
struct Center : Symbolic {
    int limitOrder=0;bool half=false;
    std::map<int,std::vector<int>> edgeMasks;
    long long centralTests=0, eligibleMasks=0, partitions=0;
    std::array<Placed,181> parts;
    std::vector<int> masks(const Bag& b,int n){
        int key=n<<12;for(int i=0;i<n;i++)key|=b.degrees[i]<<(2*i);
        if(auto it=edgeMasks.find(key);it!=edgeMasks.end())return it->second;
        auto& store=edgeMasks[key];int e=n*(n-1)/2;
        for(int mask=0;mask<(1<<e);mask++){
            auto d=b.degrees;int k=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++,k++)
                if(mask>>k&1){++d[i];++d[j];}
            if(*std::min_element(d.begin(),d.begin()+n)<3)continue;
            k=0;bool redundant=false;
            for(int i=0;i<n;i++)for(int j=i+1;j<n;j++,k++)
                if((mask>>k&1)&&d[i]>3&&d[j]>3)redundant=true;
            if(!redundant)store.push_back(mask);
        }
        return store;
    }
    void materialize(int n,int count,int mask,int graphOrder){
        std::vector<std::pair<int,int>> edges;int fresh=n;
        auto rec=[&](auto&& self,int id,const Perm& outer)->void{
            if(!id)return;
            const auto& r=recipes[id];int v=r.parallel?-1:fresh++;
            for(auto [child,p]:r.children){
                Perm labels;for(int j=0;j<4;j++)labels[j]=p[j]==4?v:outer[p[j]];
                self(self,child,labels);
            }
            if(!r.parallel)for(int j=0;j<4;j++)if(r.mask>>j&1)edges.emplace_back(outer[j],v);
        };
        for(int i=0;i<count;i++)rec(rec,parts[i].id,parts[i].labels);
        int k=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++,k++)if(mask>>k&1)edges.emplace_back(i,j);
        if(fresh!=graphOrder)throw std::logic_error("centroid witness order");
        std::ofstream out(prefix+".edges");out<<fresh<<" "<<edges.size()<<"\n";
        for(auto [a,b]:edges)out<<a<<" "<<b<<"\n";
        std::ofstream file(prefix+".order");for(int i=fresh-1;i>=0;i--)file<<i<<" ";file<<"\n";
    }
    void finish(const Bag& b,int n,int count,int order){
        ++centralTests;
        for(int mask:masks(b,n)){
            ++eligibleMasks;
            Bag h=b;bool ok=true;int k=0;
            for(int i=0;i<n&&ok;i++)for(int j=i+1;j<n&&ok;j++,k++)
                if(mask>>k&1)ok=addEdge(h,i,j);
            if(ok){found=true;materialize(n,count,mask,order);return;}
        }
    }
    void placements(const std::vector<int>& size,int n,int order,bool parallel){
        ++partitions;
        auto recur=[&](auto&& self,int pos,const Bag& b)->void{
            if(pos==(int)size.size()){finish(b,n,pos,order);return;}
            int side=parallel?4:pos;
            auto tryOne=[&](int id,int var){
                if(++tupleTests>maxAttempts*40)throw Limit("centroid_tuples");
                parts[pos]=place(id,var,side);
                for(int j=1;j<pos;j++)if(incompatible(parts[j],parts[pos]))return;
                Bag next;if(!merge(b,lift(parts[pos]),next))return;
                self(self,pos+1,next);
            };
            if(pos){
                auto options=compatibleOptions(parts[0],size[pos],side);
                for(int v:options){tryOne(v/24,v%24);if(found)return;}
            }else for(int id:layers[size[0]])for(auto v:nodes[id].variants){tryOne(id,v);if(found)return;}
        };
        Bag empty;empty.add(0,1);recur(recur,0,empty);
    }
    // At a face centroid there are arbitrarily many branches on the same
    // four terminals. Enumerate compatible multisets by increasing (cost,
    // state, orientation), with every branch at most half the interior cost.
    void faceCenter(int n){
        int cost=n-4,maximum=cost/2;
        auto build=[&](auto&& self,int slot,int left,int lo,int minCode,const Bag& bag)->void{
            if(!left){finish(bag,4,slot,n);return;}
            for(int size=lo;size<=std::min(left,maximum)&&!found;size++){
                if(left-size>0 && left-size<size)continue;
                if(layers[size].empty())continue;
                int begin=size==lo?minCode:0;
                auto one=[&](int id,int var){
                    if(id*24+var<begin)return;
                    if(++tupleTests>maxAttempts*40)throw Limit("centroid_tuples");
                    auto b=place(id,var,4);
                    for(int i=1;i<slot;i++)if(incompatible(parts[i],b))return;
                    Bag combined;if(!merge(bag,lift(b),combined))return;
                    parts[slot]=b;self(self,slot+1,left-size,size,id*24+var,combined);
                };
                if(slot){
                    auto options=compatibleOptions(parts[0],size,4);
                    for(int k:options){one(k/24,k%24);if(found)return;}
                }else{
                    for(int id:layers[size]){one(id,0);if(found)return;}
                }
            }
        };
        Bag empty;empty.add(0,1);build(build,0,cost,1,0,empty);
    }
    void centers(){
        int maxStored=ordLimit;
        for(int n=maxStored+5;n<=limitOrder&&!found;n++){
            int m=n-4;int twoThirds=(2*m+2)/3;
            if(half)faceCenter(n);
            for(int a=1;!half&&2*a<=m&&!found;a++){
                int b=m-a;if(b>twoThirds)continue;
                if(b>maxStored)throw Limit("insufficient_piece_order");
                if(layers[a].empty()||layers[b].empty()||!possiblePair(a,b,true))continue;
                placements({a,b},4,n,true);
            }
            for(int arity=half?2:3;arity<=5&&!found;arity++){
                std::vector<int> sizes;
                auto choose=[&](auto&& self,int left,int need,int lo)->void{
                    if(!need){if(!left)placements(sizes,5,n,false);return;}
                    for(int s=lo;need*s<=left && (half?2*s<=m:3*s<m) && !found;s++){
                        if(layers[s].empty())continue;
                        bool possible=true;for(int t:sizes)if(!possiblePair(t,s,false)){possible=false;break;}
                        if(!possible)continue;
                        sizes.push_back(s);self(self,left-s,need-1,s);sizes.pop_back();
                    }
                };
                choose(choose,m-1,arity,1);
            }
            std::cout<<"center "<<n<<" placements "<<centralTests<<" root_masks "<<eligibleMasks
                     <<" partitions "<<partitions<<" tuple_visits "<<tupleTests<<" found "<<found<<std::endl;
        }
    }
};
}
int main(int argc,char**argv){
    if(argc!=4&&argc!=5)return 2;
    int bound=std::stoi(argv[1]);if(bound<10||bound>180)return 2;
    bool half=argc==5&&std::string(argv[4])=="half";
    int prefixSize=half?(bound-4)/2:(2*(bound-4)+2)/3;
    Center c;c.apex=false;c.forbidden=bit(4)|bit(8)|bit(16);c.largest=16;c.ordLimit=prefixSize;
    c.half=half;c.limitOrder=bound;c.maxStates=42000;c.maxAttempts=1000000000;c.maxVisits=500000000000ll;
    c.prefix=argv[2];c.dominance=std::string(argv[3])=="dom";
    auto start=std::clock();c.runAs(c);
    if(c.found)return 0;
    if(c.limit!="order"){std::cout<<"prefix incomplete "<<c.limit<<std::endl;return 2;}
    try{c.centers();} catch(const Limit& l){std::cout<<"centroid incomplete "<<l.what()<<std::endl;return 2;}
    rusage r{};getrusage(RUSAGE_SELF,&r);
    std::cout<<"all_centers_through "<<bound<<" found "<<c.found<<" cpu_s "<<double(std::clock()-start)/CLOCKS_PER_SEC
             <<" rss_native "<<r.ru_maxrss<<std::endl;
}
