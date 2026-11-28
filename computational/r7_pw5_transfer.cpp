// Five distinct active vertices; a move owns the star of the vertex being
// forgotten, so that every original edge is decided exactly once.
#define R4_HEAP_MIB 208
#include "r4_direct_heap.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <sys/resource.h>
#include <unordered_map>
#include <vector>
using namespace std;
#ifdef R7_PW5_SHORT
using Word=uint8_t;
#else
using Word=uint32_t;
#endif
using Long=uint64_t;using Shape=array<uint8_t,6>;
constexpr int W=5,P=111;
int target;Long prohibited,keep; const int full=(1<<W)-1;
struct State{array<Word,P> pol{};array<uint8_t,W>d{};bool operator==(const State&)const=default;};
struct Map{array<int,W> perm,inv;array<uint8_t,P> src;};
vector<Shape> shapes;map<Shape,int> indexOf;vector<Map> maps;
struct Action{uint8_t from,to,shift;};
struct Rule{int u,mask,targetDegree;vector<Action> out;array<Word,P> reject{};vector<pair<int,Word>> bad;};
vector<Rule> rules;
struct Root{array<Word,P> reject{};vector<pair<int,Word>> bad;};
array<Root,1024> roots;
array<vector<int>,1024> eligible;
vector<pair<int,int>> edges;
void addShape(const Shape& x){if(!indexOf.count(x)){int i=shapes.size();indexOf[x]=i;shapes.push_back(x);}}
void initShapes(){
 addShape({});
 for(int a=0;a<W;a++)for(int b=a+1;b<W;b++)for(int m=0;m<=full;m++){
  if(m&((1<<a)|(1<<b)))continue;
  Shape s{};s[a]=b+1;s[b]=a+1;for(int i=0;i<W;i++)if(m>>i&1)s[i]=7;addShape(s);
  for(int c=0;c<W;c++)if(!s[c])for(int d=c+1;d<W;d++)if(!s[d]){Shape t=s;t[c]=d+1;t[d]=c+1;addShape(t);}
 }
 if(shapes.size()!=P)abort();
 Map act{{0,1,2,3,4},{},{}};
 do{
  for(int i=0;i<W;i++)act.inv[act.perm[i]]=i;
  for(int i=0;i<P;i++){Shape t{};auto &s=shapes[i];
   for(int a=0;a<W;a++)t[act.perm[a]]=s[a]==0||s[a]==7?s[a]:act.perm[s[a]-1]+1;
   act.src[indexOf.at(t)]=i;
  }maps.push_back(act);
 }while(next_permutation(act.perm.begin(),act.perm.end()));
}
// -1 invalid, 0 still paths, 1 closed sole path into cycle.
int join(Shape&s,int u,int v){
 int a=s[u],b=s[v];if(a==7||b==7)return -1;
 if(a==v+1){s[u]=s[v]=7;for(auto x:s)if(x&&x!=7)return -1;return 1;}
 int p=a?a-1:u,q=b?b-1:v;s[p]=q+1;s[q]=p+1;
 if(a)s[u]=7;if(b)s[v]=7;return 0;
}
void initRules(){
 for(int u=0;u<=W;u++)for(int mask=0;mask<=full;mask++){
  Rule r{u,mask,popcount(unsigned(mask)),{},{},{}};
  for(int z=0;z<P;z++)for(int subset=mask;;subset=(subset-1)&mask){
   int d=shapes[z][u]==7?2:bool(shapes[z][u]), k=popcount(unsigned(subset));
   if(d+k==0||d+k==2){
    auto s=shapes[z];int status=0;
    for(unsigned b=subset;b;b&=b-1){int v=countr_zero(b);if(v==u)v=W;
     status=join(s,u,v);if(status){if(b&(b-1))status=-1;break;}}
    if(status==1)r.reject[z]|=Word(prohibited>>k);
    if(!status){
     s[u]=s[W];s[W]=0;
     if(u!=W){for(int i=0;i<W;i++)if(s[i]==W+1)s[i]=u+1;}
     r.out.push_back({uint8_t(z),uint8_t(indexOf.at(s)),uint8_t(k)});
    }
   }if(!subset)break;
  }
  for(int j=0;j<P;j++)if(r.reject[j])r.bad.emplace_back(j,r.reject[j]);
  rules.push_back(std::move(r));
 }
}
// A subset of central edges closes a path forest in independently owned edges.
void initRoot(){
 for(int i=0;i<W;i++)for(int j=i+1;j<W;j++)edges.emplace_back(i,j);
 for(int subset=1;subset<1024;subset++)for(int i=0;i<P;i++){
   auto s=shapes[i];int status=0;
   for(unsigned m=subset;m;m&=m-1){auto [a,b]=edges[countr_zero(m)];status=join(s,a,b);if(status){if(m&(m-1))status=-1;break;}}
   if(status==1)roots[subset].reject[i]=Word(prohibited>>popcount(unsigned(subset)));
 }
 for(int j=0;j<10;j++)for(int m=0;m<1024;m++)if(m&(1<<j))
   for(int i=0;i<P;i++)roots[m].reject[i]|=roots[m^(1<<j)].reject[i];
 for(auto&r:roots)for(int i=0;i<P;i++)if(r.reject[i])r.bad.emplace_back(i,r.reject[i]);
 for(int code=0;code<1024;code++)for(int m=0;m<1024;m++){
   array<int,W>d;for(int j=0;j<W;j++)d[j]=code>>(2*j)&3;
   for(unsigned b=m;b;b&=b-1){auto [u,v]=edges[countr_zero(b)];d[u]++;d[v]++;}
   if(*min_element(d.begin(),d.end())<3)continue;
   bool minimal=true;for(unsigned b=m;b;b&=b-1){auto[u,v]=edges[countr_zero(b)];if(d[u]>3&&d[v]>3){minimal=false;break;}}
   if(minimal)eligible[code].push_back(m);
 }
}
vector<int> sameDegrees[1024];int code(const array<uint8_t,W>&d){int c=0;for(int i=0;i<W;i++)c|=d[i]<<(2*i);return c;}
void initPerms(){
 for(int c=0;c<1024;c++){array<int,W>d;for(int i=0;i<W;i++)d[i]=c>>(2*i)&3;
 for(int j=0;j<int(maps.size());j++){array<int,W>q;for(int i=0;i<W;i++)q[i]=d[maps[j].inv[i]];
  if(is_sorted(q.begin(),q.end()))sameDegrees[c].push_back(j);}}
}
int canonical(State&s){
 const auto &choices=sameDegrees[code(s.d)];int best=choices.front();
 for(int k:choices){if(k==best)continue;for(int j=1;j<P;j++){auto a=s.pol[maps[k].src[j]],b=s.pol[maps[best].src[j]];if(a!=b){if(a<b)best=k;break;}}}
 if(best){State x;for(int i=0;i<W;i++)x.d[i]=s.d[maps[best].inv[i]];
 for(int i=0;i<P;i++)x.pol[i]=s.pol[maps[best].src[i]];s=x;}
 return best;
}
bool anyBad(const State&s,const vector<pair<int,Word>>& tests){for(auto [j,m]:tests)if(s.pol[j]&m)return true;return false;}
int closure(const State&s){for(int m:eligible[code(s.d)])if(!anyBad(s,roots[m].bad))return m;return -1;}
bool step(const State&s,const Rule&r,State&t){
 if((r.u==W?0:s.d[r.u])+r.targetDegree<3||anyBad(s,r.bad))return false;
 for(int i=0;i<W;i++)t.d[i]=min(3,(r.u==i?0:int(s.d[i]))+(r.mask>>i&1));
 for(auto e:r.out)t.pol[e.to]|=Word((Long(s.pol[e.from])<<e.shift)&keep);
 return true;
}
struct Node{State s;int from,chain;uint8_t rule,perm;};
struct Atlas{
 vector<Node> nodes;vector<int> buckets;
 explicit Atlas(int cap):buckets(bit_ceil(unsigned(cap)*2),-1){nodes.reserve(cap);}
 int insert(Node&& z){Long h=1469598103934665603ull;for(auto v:z.s.pol)h=(h^v)*1099511628211ull;h=(h^code(z.s.d))*1099511628211ull;
  auto& head=buckets[(h^(h>>31))&(buckets.size()-1)];for(int x=head;x>=0;x=nodes[x].chain)if(nodes[x].s==z.s)return -1;
  z.chain=head;head=nodes.size();nodes.push_back(std::move(z));return head;
 }
};
void save(const Atlas&a,int id,int root,const string& stem){
 vector<int> history;while(a.nodes[id].from>=0){history.push_back(id);id=a.nodes[id].from;}reverse(history.begin(),history.end());
 vector<pair<int,int>> es;array<int,6> slots{0,1,2,3,4,-1};int next=W;ofstream bags(stem+".bags");
 for(int j:history){auto& n=a.nodes[j];auto& r=rules[n.rule];slots[W]=next++;
 for(auto x:slots)bags<<x<<" ";bags<<"\n";
 for(int i=0;i<W;i++)if(r.mask>>i&1)es.emplace_back(slots[r.u],slots[i==r.u?W:i]);
 slots[r.u]=slots[W];auto old=slots;for(int i=0;i<W;i++)slots[maps[n.perm].perm[i]]=old[i];}
 for(int j=0;j<10;j++)if(root>>j&1)es.emplace_back(slots[edges[j].first],slots[edges[j].second]);
 for(int i=0;i<W;i++)bags<<slots[i]<<" ";bags<<"\n";
 ofstream out(stem+".edges");out<<next<<" "<<es.size()<<"\n";for(auto[u,v]:es)out<<u<<" "<<v<<"\n";
}
#ifndef R7_PW5_EMBED
int main(int argc,char**argv){
 if(argc!=4)return 2;bool triangle=argv[1][0]=='t';target=atoi(argv[1]+int(triangle));int cap=atoi(argv[2]);
 #ifdef R7_PW5_SHORT
 if(target!=8||cap<10||cap>1500000)return 2;
#else
 if((target!=16&&target!=32)||cap<10||cap>405000)return 2;
#endif
 prohibited=(1ull<<4)|(1ull<<8);if(triangle)prohibited|=1ull<<3;if(target>=16)prohibited|=1ull<<16;if(target==32)prohibited|=1ull<<32;keep=(1ull<<target)-1;
 initShapes();initRules();initRoot();initPerms();
 Atlas a(cap);State empty;empty.pol[0]=1;a.insert({empty,-1,-1,0,0}); int l=0,r=1;long long tests=0,passed=0,rootTests=0;
 string status="closed";
 for(int n=W;l<r;n++){
   int expanded=0;bool stop=false;
   for(int i=l;i<r&&!stop;i++){auto&s=a.nodes[i].s;rootTests++;int root=closure(s);
    if(root>=0){status="witness";save(a,i,root,argv[3]);stop=true;break;}
    for(int k=0;k<int(rules.size());k++){
     tests++;State t;if(!step(s,rules[k],t))continue;passed++;int p=canonical(t);
     a.insert({t,i,-1,uint8_t(k),uint8_t(p)});
     if(int(a.nodes.size())>=cap){status="state_cap";stop=true;break;}
    }if(!stop)expanded++;
   }
   cout<<"order "<<n<<" layer "<<r-l<<" expanded "<<expanded<<" discovered "<<a.nodes.size()<<endl;
   if(stop)break;l=r;r=a.nodes.size();
 }
 rusage rr;getrusage(RUSAGE_SELF,&rr);cout<<"result "<<status<<" target "<<target<<" states "<<a.nodes.size()<<" transfers "<<tests<<" allowed "<<passed<<" root_states "<<rootTests<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<" rss_bytes "<<rr.ru_maxrss<<" heap_bytes "<<direct_heap::peak<<endl;
}

#endif
