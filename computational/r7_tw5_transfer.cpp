// Five-terminal pieces and six-terminal joins. Endpoints have a partner,
// saturated terminals have code 7. A coefficient is a set of total lengths.
#include "r4_direct_heap.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#include <sys/resource.h>
using Bits=std::uint64_t;
using Shape=std::array<unsigned char,6>;
using Degrees=std::array<unsigned char,6>;
using Perm=std::array<int,6>;
using Row=std::pair<unsigned short,std::uint32_t>;
struct State{Degrees degree{};std::vector<Row> row{{0,1}};auto operator<=>(const State&)const=default;};
struct Bounds:std::runtime_error{using runtime_error::runtime_error;};
struct Basis {
 int k;std::vector<Shape> shape;std::map<Shape,int> index;
 std::vector<Perm> perms;std::vector<std::vector<int>> image;std::vector<std::vector<short>> glue;
 int edgeId[6][6]{};
 int id(Shape s){return index.at(s);}
 void enumerate(int at,Shape s,bool paired){
    if(at==k){if(paired||s==Shape{}){int i=shape.size();index.emplace(s,i);shape.push_back(s);}return;}
    if(s[at]){enumerate(at+1,s,paired);return;}
    enumerate(at+1,s,paired);s[at]=7;enumerate(at+1,s,paired);
    for(int j=at+1;j<k;j++)if(!s[j]){s[at]=j+1;s[j]=at+1;enumerate(at+1,s,true);s[j]=0;}
 }
 Shape relabel(const Shape& s,const Perm& p)const{
    Shape t{};for(int a=0;a<k;a++)t[p[a]]=s[a]==0||s[a]==7?s[a]:p[s[a]-1]+1;
    return t;
 }
 int product(const Shape& a,const Shape& b){
    Shape out{};int parent[6]={0,1,2,3,4,5};int closed=0;
    auto root=[&](int v){while(v!=parent[v])v=parent[v];return v;};
    for(int i=0;i<k;i++){
        if((a[i]==7&&b[i])||(b[i]==7&&a[i]))return -1;
        if(a[i]==7||b[i]==7||(a[i]&&b[i]))out[i]=7;
    }
    for(auto* t:{&a,&b})for(int v=0;v<k;v++)if((*t)[v]>v+1&&(*t)[v]!=7){
        int x=root(v),y=root((*t)[v]-1);if(x==y)++closed;else parent[x]=y;
    }
    for(int i=0;i<k;i++)if(out[i]!=7&&(a[i]||b[i])){
        if(closed)return -1;
        for(int j=i+1;j<k;j++)if(out[j]!=7&&(a[j]||b[j])&&root(i)==root(j)){out[i]=j+1;out[j]=i+1;}
    }
    return closed?(closed==1?-2:-1):id(out);
 }
 Basis(int size):k(size){
    enumerate(0,{},false);
    Perm p{0,1,2,3,4,5};
    do{perms.push_back(p);image.emplace_back();for(auto& s:shape)image.back().push_back(id(relabel(s,p)));}
    while(std::next_permutation(p.begin(),p.begin()+k));
    for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){
        Shape edge{};edge[i]=j+1;edge[j]=i+1;edgeId[i][j]=edgeId[j][i]=id(edge);
    }
    for(auto& a:shape){glue.emplace_back();for(auto& b:shape)glue.back().push_back(product(a,b));}
 }
 State rotate(const State& a,int r)const{
    State out;out.row.clear();
    for(int i=0;i<k;i++)out.degree[perms[r][i]]=a.degree[i];
    for(auto [x,w]:a.row)out.row.emplace_back(image[r][x],w);
    std::sort(out.row.begin(),out.row.end());return out;
 }
 State canonical(const State& a)const{
    Degrees sorted=a.degree;std::sort(sorted.begin(),sorted.begin()+k);
    State best;bool first=true;
    for(int i=0;i<(int)perms.size();i++){
        bool ok=true;for(int j=0;j<k;j++)if(sorted[perms[i][j]]!=a.degree[j]){ok=false;break;}
        if(!ok)continue;
        auto trial=rotate(a,i);if(first||trial<best){best=std::move(trial);first=false;}
    }
    return best;
 }
};
struct Recipe{
 int type=0,left=0,right=0,mask=0;Perm orientation{0,1,2,3,4,5};Perm canonical{0,1,2,3,4,5};
};
struct Catalogue{
 std::map<State,int> lookup;std::vector<const State*> state;std::vector<Recipe> recipe;
 std::vector<std::vector<int>> layers;
 explicit Catalogue(int n):layers(n+1){}
};
struct Transfer{
 int target,cap,order;Bits forbid,keep;long long limit,tests=0,rootTests=0,merges=0;
 Basis five{5},six{6};Catalogue P,J;
 bool found=false,closed=false;std::string output,stop="order";
 std::array<std::uint32_t,700> tmp{};
 std::vector<int> lift,project;std::vector<std::vector<int>> byDegree;
 Transfer(int t,Bits f,int n,int maxStates,long long ops,std::string path):
    target(t),cap(maxStates),order(n),forbid(f),keep((Bits(1)<<t)-1),limit(ops),P(n),J(n),output(path){
    for(auto& s:five.shape)lift.push_back(six.id(s));
    for(auto s:six.shape){
        if(s[5]&&s[5]!=7){project.push_back(-1);continue;}
        s[5]=0;project.push_back(five.id(s));
    }
    if(six.shape.size()>tmp.size())throw std::runtime_error("basis");
 }
 void tick(){if(++tests>limit)throw Bounds("operations");}
 bool merge(const State& a,const State& b,Basis& basis,State& out){
    ++merges;std::fill(tmp.begin(),tmp.begin()+basis.shape.size(),0);
    for(auto [i,aa]:a.row)for(auto [j,bb]:b.row){
        int h=basis.glue[i][j];if(h==-1)continue;
        Bits sums=0;for(auto x=aa;x;x&=x-1)sums|=Bits(bb)<<std::countr_zero(x);
        if(h==-2){if(sums&forbid)return false;}else tmp[h]|=sums&keep;
    }
    for(int i=0;i<basis.k;i++)out.degree[i]=std::min(3,a.degree[i]+b.degree[i]);
    out.row.clear();for(int i=0;i<(int)basis.shape.size();i++)if(tmp[i])out.row.emplace_back(i,tmp[i]);
    return true;
 }
 bool edge(State& s,int a,int b,Basis& basis){
    State e;e.degree[a]=e.degree[b]=1;e.row.emplace_back(basis.edgeId[a][b],2);
    State out;if(!merge(s,e,basis,out))return false;s=std::move(out);return true;
 }
 int add(Catalogue& cat,Basis& basis,const State& s,int cost,Recipe rec){
    State key=basis.canonical(s);
    if(cat.lookup.contains(key))return -1;
    if(P.state.size()+J.state.size()>=std::size_t(cap))throw Bounds("states");
    int id=cat.state.size();
    for(int r=0;r<(int)basis.perms.size();r++)if(basis.rotate(s,r)==key){rec.canonical=basis.perms[r];break;}
    auto it=cat.lookup.emplace(std::move(key),id).first;cat.state.push_back(&it->first);
    cat.recipe.push_back(rec);cat.layers[cost].push_back(id);return id;
 }
 void rebuild(bool join,int id,const Perm& outer,int& fresh,std::vector<std::pair<int,int>>& es){
    auto rec=(join?J:P).recipe[id];if(rec.type==0)return;
    Perm lab{};for(int i=0;i<(join?6:5);i++)lab[i]=outer[rec.canonical[i]];
    if(join){
        rebuild(true,rec.left,lab,fresh,es);Perm inner{};
        for(int i=0;i<5;i++)inner[i]=lab[rec.orientation[i]];
        rebuild(false,rec.right,inner,fresh,es);
    }else{
        lab[5]=fresh++;for(int i=0;i<5;i++)if(rec.mask>>i&1)es.emplace_back(lab[i],lab[5]);
        Perm inner{};for(int i=0;i<6;i++)inner[i]=lab[rec.orientation[i]];
        rebuild(true,rec.left,inner,fresh,es);
    }
 }
 void save(int id,int mask){
    std::vector<std::pair<int,int>> es;int fresh=5;rebuild(false,id,{0,1,2,3,4,5},fresh,es);
    int t=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,t++)if(mask>>t&1)es.emplace_back(i,j);
    std::ofstream o(output+".edges");o<<fresh<<" "<<es.size()<<"\n";for(auto [a,b]:es)o<<a<<" "<<b<<"\n";
 }
 void root(int id){
    const State& s=*P.state[id];
    for(int mask=0;mask<1024;mask++){
        Degrees d=s.degree;int t=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,t++)if(mask>>t&1){++d[i];++d[j];}
        if(*std::min_element(d.begin(),d.begin()+5)<3)continue;
        // It is sufficient to try edge-minimal degree-feasible root masks.
        t=0;bool minimal=true;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,t++)if((mask>>t&1)&&d[i]>3&&d[j]>3)minimal=false;
        if(!minimal)continue;
        ++rootTests;State h=s;bool ok=true;t=0;
        for(int i=0;i<5&&ok;i++)for(int j=i+1;j<5&&ok;j++,t++)if(mask>>t&1)ok=edge(h,i,j,five);
        if(ok){found=true;save(id,mask);return;}
    }
 }
 void forget(int id,int cost){
    const auto& base=*J.state[id];std::set<State> tried;
    for(int v=0;v<6;v++){
        Perm p{0,1,2,3,4,5};std::swap(p[v],p[5]);
        int r=std::lower_bound(six.perms.begin(),six.perms.end(),p)-six.perms.begin();
        auto moved=six.rotate(base,r);
        if(!tried.insert(moved).second)continue;
        for(int mask=0;mask<32;mask++){
            tick();if(moved.degree[5]+std::popcount(unsigned(mask))<3)continue;
            State h=moved;bool ok=true;
            for(int i=0;i<5&&ok;i++)if(mask>>i&1)ok=edge(h,i,5,six);
            if(!ok)continue;
            State s;s.degree=h.degree;s.degree[5]=0;
            std::fill(tmp.begin(),tmp.begin()+five.shape.size(),0);
            for(auto [i,w]:h.row)if(project[i]>=0)tmp[project[i]]|=w;
            s.row.clear();for(int i=0;i<(int)five.shape.size();i++)if(tmp[i])s.row.emplace_back(i,tmp[i]);
            int idx=add(P,five,s,cost,{1,id,0,mask,p});
            if(idx>=0){root(idx);if(found)return;}
        }
    }
 }
 void join(int pid,int jid,int cost,const std::vector<std::pair<State,Perm>>& variants){
    for(const auto& [atom,p]:variants){tick();State out;
        if(!merge(*J.state[jid],atom,six,out))continue;
        add(J,six,out,cost,{2,jid,pid,0,p});
    }
 }
 void run(){
    add(P,five,{},0,{});add(J,six,{},0,{});root(0);int pmax=0,jmax=0;stop="order";
    try{for(int n=1;n<=order&&!found;n++){
        for(int id:J.layers[n-1]){forget(id,n);if(found)break;}if(found)break;
        if(!P.layers[n].empty())pmax=n;
        for(int a=1;a<=n;a++){
            if(J.layers[n-a].empty())continue;
            for(int pid:P.layers[a]){
                State atom=*P.state[pid];for(auto& [x,w]:atom.row)x=lift[x];
                std::map<State,Perm> seen;
                for(int r=0;r<(int)six.perms.size();r++)seen.try_emplace(six.rotate(atom,r),six.perms[r]);
                std::vector<std::pair<State,Perm>> variants(seen.begin(),seen.end());
                for(int jid:J.layers[n-a])join(pid,jid,n,variants);
            }
        }
        if(!J.layers[n].empty())jmax=n;
        std::cout<<n<<" P "<<P.layers[n].size()<<" J "<<J.layers[n].size()<<" root "<<rootTests<<" ops "<<tests<<std::endl;
        if(n>=std::max(jmax+1,jmax+pmax)){closed=true;stop="fixed";break;}
    }}catch(const Bounds& e){stop=e.what();}catch(const std::bad_alloc&){stop="heap";}
    rusage u{};getrusage(RUSAGE_SELF,&u);
    std::cout<<"found "<<found<<" closed "<<closed<<" stop "<<(found?"witness":stop)<<" P "<<P.state.size()<<" J "<<J.state.size()<<" root "<<rootTests<<" ops "<<tests<<" merged "<<merges<<" cpu "<<double(std::clock())/CLOCKS_PER_SEC<<" rss "<<u.ru_maxrss<<std::endl;
 }
};
int main(int argc,char**argv){
 if(argc!=6)return 2;std::string type=argv[1];int k=std::stoi(type.substr(1));Bits f=0;
 if(type[0]=='g'){for(int j=3;j<=k;j++)f|=Bits(1)<<j;}
 else {for(int j=4;j<=k;j*=2)f|=Bits(1)<<j;if(type[0]=='t')f|=8;}
 Transfer(k,f,std::stoi(argv[2]),std::stoi(argv[3]),std::stoll(argv[4]),argv[5]).run();
}
