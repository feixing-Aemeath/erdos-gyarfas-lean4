// Literal colored-isomorphism replay. The first k labels are boundary vertices.
#define main r6_packed_program
#include "r6_peel_packed.cpp"
#undef main
#include <map>
#include <numeric>
#include <set>
using Permutation=array<int,6>;
struct LitTable{vector<vector<H>> layers;vector<set<Packed>> keys;LitTable():layers(36),keys(36){}};
struct Literal{
 int triangleLimit=1;
 int target;bool triangle;long long budget,ops=0,rootTests=0,joins=0;int cap;
 bool found=false;string prefix;
 LitTable P,J;
 bool forbidden(int len)const{return (triangle&&len==3)||len==4||len==8||(target>=16&&len==16)||(target>=32&&len==32);}
 H orient(const H& g,const Permutation& p,int k,int out){
    H h;h.n=g.n+out-k;
    auto lab=[&](int i){return i<k?p[i]:i+out-k;};
    for(int i=0;i<g.n;i++)for(Word z=g.a[i]&(bt(i)-1);z;z&=z-1){
        int j=countr_zero(z),u=lab(i),v=lab(j);h.a[u]|=bt(v);h.a[v]|=bt(u);
    }
    return h;
 }
 int triangles(const H& g)const{
    int n=0;for(int a=0;a<g.n;a++)for(Word q=g.a[a]&(bt(a)-1);q;q&=q-1){int b=countr_zero(q);n+=popcount(g.a[a]&g.a[b]&(bt(b)-1));}
    return n;
 }
 bool safeEdge(H& h,int a,int b)const{
    if((h.a[a]&h.a[b]) && triangles(h)+popcount(h.a[a]&h.a[b])>triangleLimit)return false;
    for(int l:{3,4,8,16,32})if(l<=h.n&&forbidden(l)&&path(h,a,b,l-1,bt(a)))return false;
    h.a[a]|=bt(b);h.a[b]|=bt(a);return true;
 }
 void root(const H& g){
    for(int m=0;m<1024;m++){
        int d[5];for(int i=0;i<5;i++)d[i]=popcount(g.a[i]);int b=0;
        for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,b++)if(m>>b&1){++d[i];++d[j];}
        if(*min_element(d,d+5)<3)continue;b=0;bool ok=true;
        for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,b++)if((m>>b&1)&&d[i]>3&&d[j]>3)ok=false;
        if(!ok)continue;
        rootTests++;b=0;auto h=g;
        for(int i=0;i<5&&ok;i++)for(int j=i+1;j<5&&ok;j++,b++)if(m>>b&1)ok=safeEdge(h,i,j);
        if(ok){found=true;ofstream out(prefix+".edges");int sum=0;for(int i=0;i<h.n;i++)sum+=popcount(h.a[i]);
            out<<h.n<<" "<<sum/2<<"\n";for(int i=0;i<h.n;i++)for(Word z=h.a[i]&(bt(i)-1);z;z&=z-1)out<<i<<" "<<countr_zero(z)<<"\n";return;}
    }
 }
 void add(const H& g,int k,int n){
    auto& t=k==5?P:J;Colors colors{};for(int i=k;i<g.n;i++)colors[i]=1;
    auto key=canon(g,colors);
    if(!t.keys[n].insert(key).second)return;
    if(int(t.layers[n].size())>=cap)throw runtime_error("layer");
    t.layers[n].push_back(decode(key,g.n));
    if(k==5)root(t.layers[n].back());
 }
 void append(const H& a,const H& b,int n){
    if(++ops>budget)throw runtime_error("ops");
    H h=a;h.n=a.n+b.n-6;if(h.n>maxn)throw runtime_error("order");
    for(int v=6;v<b.n;v++){
        int x=a.n+v-6;
        for(Word z=b.a[v]&(bt(v)-1);z;z&=z-1){
            int u=countr_zero(z),y=u<6?u:a.n+u-6;
            if(!safeEdge(h,x,y))return;
        }
    }
    ++joins;add(h,6,n);
 }
 void run(){
    H p;p.n=5;H j;j.n=6;add(p,5,0);add(j,6,0);int pm=0,jm=0;bool closed=false;string stop="order";
    try{for(int n=1;n<=min(32,maxn-6)&&!found;n++){
        for(const H& g:J.layers[n-1])for(int u=0;u<6;u++){
            Permutation p{0,1,2,3,4,5};swap(p[u],p[5]);auto moved=orient(g,p,6,6);
            for(int m=0;m<32&&!found;m++){
                if(++ops>budget)throw runtime_error("ops");
                if(popcount(moved.a[5])+popcount(unsigned(m))<3)continue;
                H h=moved;bool ok=true;for(int i=0;i<5&&ok;i++)if(m>>i&1)ok=safeEdge(h,i,5);
                if(ok)add(h,5,n);
            }
        }
        if(found)break;
        if(!P.layers[n].empty())pm=n;
        for(int cost=1;cost<=n;cost++){
            if(J.layers[n-cost].empty())continue;
            for(const H& part:P.layers[cost]){
                int nt=triangles(part);vector<const H*> suitable;
                for(auto& j:J.layers[n-cost])if(nt+triangles(j)<=triangleLimit)suitable.push_back(&j);
                if(suitable.empty())continue;
                set<Packed> orbit;
                Permutation p{0,1,2,3,4,5};
                do{
                    auto h=orient(part,p,5,6);Colors col{};for(int i=0;i<h.n;i++)col[i]=min(i,6);
                    auto key=canon(h,col);if(!orbit.insert(key).second)continue;
                    for(const H* j:suitable)append(*j,h,n);
                }while(next_permutation(p.begin(),p.end()));
            }
        }
        if(!J.layers[n].empty())jm=n;
        cout<<n<<" P "<<P.layers[n].size()<<" J "<<J.layers[n].size()<<" ops "<<ops<<endl;
        if(n>=max(jm+1,jm+pm)){closed=true;stop="fixed";break;}
    }}catch(const runtime_error& e){stop=e.what();}catch(const bad_alloc&){stop="heap";}
    rusage usage{};getrusage(RUSAGE_SELF,&usage);
    ofstream ledger(prefix+".tsv");ledger<<"terminals interior adjacency_masks_decimal\n";int count5=0,count6=0;
    for(int k:{5,6}){auto& t=k==5?P:J;for(int n=0;n<(int)t.layers.size();n++)for(auto& g:t.layers[n]){
        (k==5?count5:count6)++;ledger<<k<<" "<<n;for(int u=0;u<g.n;u++)ledger<<" "<<g.a[u];ledger<<"\n";
    }}
    cout<<"found "<<found<<" closed "<<closed<<" stop "<<stop<<" P "<<count5<<" J "<<count6<<" root "<<rootTests<<" accepted_joins "<<joins<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<" rss "<<usage.ru_maxrss<<endl;
 }
};
int main(int argc,char**argv){
 if(argc!=6)return 2;Literal x{};x.target=stoi(argv[1]);x.triangle=false;x.triangleLimit=stoi(argv[5]);x.cap=stoi(argv[2]);x.budget=stoll(argv[3]);x.prefix=argv[4];x.run();
}
