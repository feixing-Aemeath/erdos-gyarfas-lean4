// Literal-graph cross-check of every retained pathwidth-five profile.
#define R7_PW5_EMBED
#include <cstdint>
#include "r7_pw5_transfer.cpp"
struct Literal{
 int n=W;array<Long,62> row{};array<int,W> slots{0,1,2,3,4};
 void edge(int u,int v){if(u==v||(row[u]>>v&1))abort();row[u]|=1ull<<v;row[v]|=1ull<<u;}
 bool path(int u,int v,int distance,Long used)const{
  if(distance==1)return row[u]>>v&1;
  for(Long t=row[u]&~used&~(1ull<<v);t;t&=t-1){int w=countr_zero(t);if(path(w,v,distance-1,used|(1ull<<w)))return true;}
  return false;
 }
 bool safeEdge(int u,int v)const{
  for(int k=3;k<=target&&k<=n;k++)if((prohibited & (1ull<<k)) && path(u,v,k-1,1ull<<u))return false;
  return true;
 }
 bool attach(int opIndex,int perm,bool check){
  auto& op=rules[opIndex];if(n>=62)abort();int fresh=n++,u=op.u==W?fresh:slots[op.u];
  if(check&&popcount(row[u])+popcount(unsigned(op.mask))<3)return false;
  for(int j=0;j<W;j++)if(op.mask>>j&1){
   int v=(op.u==j?fresh:slots[j]);if(check&&!safeEdge(u,v))return false;edge(u,v);
  }
  if(op.u<W)slots[op.u]=fresh;auto prev=slots;
  for(int i=0;i<W;i++)slots[maps[perm].perm[i]]=prev[i];return true;
 }
 bool finishMask(int mask)const{
  Literal g=*this;
  for(unsigned b=mask;b;b&=b-1){auto[u,v]=edges[countr_zero(b)];u=slots[u];v=slots[v];if(!g.safeEdge(u,v))return false;g.edge(u,v);}
  for(int v:slots)if(popcount(g.row[v])<3)return false;return true;
 }
 State signature()const{
  struct Path{Long used;int len,a,b,inside;};vector<Path> paths;State s;s.pol[0]=1;
  array<int,62> label;label.fill(-1);for(int i=0;i<W;i++){label[slots[i]]=i;s.d[i]=min(3,popcount(row[slots[i]]));}
  for(int i=0;i<W;i++){
   auto visit=[&](auto&& self,int u,int len,Long used,int inside)->void{
    int j=label[u];
    if(j>i){Shape shape{};shape[i]=j+1;shape[j]=i+1;for(int k=0;k<W;k++)if(inside>>k&1)shape[k]=7;
     s.pol[indexOf.at(shape)]|=Word(1)<<len;
     if(popcount(unsigned(inside))<=1)paths.push_back({used,len,i,j,inside});
    }
    if(len>=target-1)return;if(len&&j>=0)inside|=1<<j;
    for(Long t=row[u]&~used;t;t&=t-1){int x=countr_zero(t);self(self,x,len+1,used|(1ull<<x),inside);}
   };
   visit(visit,slots[i],0,1ull<<slots[i],0);
  }
  for(size_t i=0;i<paths.size();i++)for(size_t j=0;j<i;j++){
   auto&a=paths[i];auto&b=paths[j];if((a.used&b.used)||a.len+b.len>=target)continue;
   Shape q{};q[a.a]=a.b+1;q[a.b]=a.a+1;q[b.a]=b.b+1;q[b.b]=b.a+1;
   int mask=a.inside|b.inside;for(int k=0;k<W;k++)if(mask>>k&1)q[k]=7;
   s.pol[indexOf.at(q)]|=Word(1)<<(a.len+b.len);
  }
  return s;
 }
};
Literal materialize(const Atlas&a,int id){
 vector<int> steps;for(;a.nodes[id].from>=0;id=a.nodes[id].from)steps.push_back(id);
 Literal g;for(auto it=steps.rbegin();it!=steps.rend();it++){auto&n=a.nodes[*it];g.attach(n.rule,n.perm,false);}return g;
}
int main(int argc,char**argv){
 if(argc!=3)return 2;bool triangle=argv[1][0]=='t';target=atoi(argv[1]+int(triangle));int stride=atoi(argv[2]);if((target!=8&&target!=16&&target!=32)||stride<1)return 2;
 prohibited=(1ull<<4)|(1ull<<8);if(triangle)prohibited|=1ull<<3;if(target>=16)prohibited|=1ull<<16;if(target==32)prohibited|=1ull<<32;keep=(1ull<<target)-1;
 initShapes();initRules();initRoot();initPerms();
 Atlas a(100000);State empty;empty.pol[0]=1;a.insert({empty,-1,-1,0,0});
 long long checks=0,rootsChecked=0,moveChecks=0;
 for(int id=0;id<int(a.nodes.size());id++){
  const State& old=a.nodes[id].s;bool check=id%stride==0;
  Literal g;if(check){checks++;g=materialize(a,id);if(!(g.signature()==old)){cerr<<"signature "<<id<<endl;return 2;}
   if(closure(old)>=0)abort();
   for(int mask:eligible[code(old.d)]){rootsChecked++;bool allows=!anyBad(old,roots[mask].bad);
    if(g.finishMask(mask)!=allows){cerr<<"root "<<id<<" "<<mask<<endl;return 2;}}}
  for(int i=0;i<int(rules.size());i++){
   State next;bool allowed=step(old,rules[i],next);
   if(check){moveChecks++;Literal h=g;if(h.attach(i,0,true)!=allowed){cerr<<"move "<<id<<" "<<i<<endl;return 2;}}
   if(allowed){int p=canonical(next);a.insert({next,id,-1,uint8_t(i),uint8_t(p)});if(a.nodes.size()>=100000)abort();}
  }
 }
 rusage r;getrusage(RUSAGE_SELF,&r);
 cout<<"target "<<target<<" states "<<a.nodes.size()<<" checked_profiles "<<checks<<" checked_moves "<<moveChecks<<" eligible_minimal_masks_checked "<<rootsChecked<<" all_agree 1 cpu_seconds "<<double(clock())/CLOCKS_PER_SEC<<" rss_bytes "<<r.ru_maxrss<<" heap_bytes "<<direct_heap::peak<<endl;
}
