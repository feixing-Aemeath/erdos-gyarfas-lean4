// A graph with at least two triangles: root a closest pair and their geodesic.
// Four/eight/sixteen cycles are forbidden; final minimum degree is three.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <sys/resource.h>
using namespace std;
using M=uint64_t;
M bt(int u){return M(1)<<u;}
int ix(M &m){int i=countr_zero(m);m&=m-1;return i;}
struct Search {
 int n,cap,dist,stopped=0;M sealed=0;array<M,60>a{};
 uint64_t nodes=0,budget,geometry=0;
 Search(int N,int d,int t1,int t2,uint64_t budget):cap(N),dist(d),budget(budget){
   if(d==0){n=5;edge(0,1);edge(0,2);edge(1,2);edge(0,3);edge(0,4);edge(3,4);sealed=30;}
   else{
    n=d+5;
    for(int j:{0,3}){edge(j,j+1);edge(j,j+2);edge(j+1,j+2);}
    int v=0;for(int u=6;u<n;u++){edge(v,u);v=u;}edge(v,3);
    sealed=(t1?(bt(0)|bt(1)):(bt(1)|bt(2)))|(t2?(bt(3)|bt(4)):(bt(4)|bt(5)));
   }
 }
 void edge(int v,int w){a[v]^=bt(w);a[w]^=bt(v);}
 bool grow(int v)const{
  int d=popcount(a[v]);if(d<3)return true;if((sealed&bt(v))||d>=(cap-1)/2)return false;
  for(M q=a[v];q;)if(popcount(a[ix(q)])>3)return false;return true;
 }
 bool twin(int v,M earlier)const{
  // The distance roots and certified-cubic labels must be fixed setwise.
  if(v<dist+5)return false;earlier&=~(bt(dist+5)-1);
  while(earlier){int y=ix(earlier);if(!((a[v]^a[y])&~(bt(v)|bt(y))))return true;}return false;
 }
 template<int extra> void paths(int v,int depth,int limit,M used,M &allowed)const{
  if(depth==3-extra||depth==7-extra||depth==15-extra)allowed&=~bt(v);
  if(!allowed||depth==limit)return;
  for(M q=a[v]&~used;q&&allowed;){int y=ix(q);paths<extra>(y,depth+1,limit,used|bt(y),allowed);}
 }
 template<int extra> M valid(int x,M choices,M used=0,int maxlen=16)const{
  if(!choices)return 0;int bound=min(maxlen,n);
  paths<extra>(x,0,(bound>=16?15:bound>=8?7:3)-extra,used|bt(x),choices);return choices;
 }
 bool separated()const{
  if(dist<=0)return true;
  // Distinct triangles must be at distance at least dist. Record all triangles
  // literally, including any third triangle created after reaching this node.
  array<M,60> tris;int nt=0;M verts=0;
  for(int v=0;v<n;v++)for(M q=a[v]&(bt(v)-1);q;){int w=ix(q);
   M common=a[v]&a[w]&(bt(w)-1);while(common){int u=ix(common);M tri=bt(u)|bt(v)|bt(w);
     if(tri&verts)return false;verts|=tri;tris[nt++]=tri;}}
  if(dist==1)return true;
  for(int i=0;i<nt;i++){
   M seen=tris[i],front=seen;
   for(int t=1;t<dist;t++){M next=0;for(M f=front;f;)next|=a[ix(f)];front=next&~seen;seen|=front;
    if(front&verts&~tris[i])return false;if(!front)break;}
  }
  return true;
 }
 void walk(bool touch=true){
  if(stopped)return;if(++nodes>budget){stopped=1;return;}
  if(touch&&!separated()){geometry++;return;}
  M movable=0,under=0;int x=-1,need=4,slack=100;
  for(int v=0;v<n;v++){int d=popcount(a[v]);if(grow(v))movable|=bt(v);
   if(d<3){under|=bt(v);if(3-d<need){x=v;need=3-d;}}}
  if(x<0){stopped=2;cout<<"WITNESS "<<n<<endl;for(int v=0;v<n;v++)for(M f=a[v]&(bt(v)-1);f;)cout<<v<<" "<<ix(f)<<"\n";return;}
  M dest=movable&~(bt(x)|a[x]);
  if(cap-n<=1){for(M f=under;f;){int v=ix(f),k=3-popcount(a[v]);M cand=valid<0>(v,movable&~(bt(v)|a[v]),0,8);
    int delta=popcount(cand)+cap-n-k;if(delta<0)return;
    if(delta<slack){slack=delta;x=v;need=k;dest=cand;}}
  }
  if(n+need<=cap){int old=n;for(int j=0;j<need;j++)edge(x,n++);walk(false);while(n>old)edge(x,--n);}
  if(stopped)return;dest=valid<0>(x,dest);M prev=0;
  while(dest&&!stopped){
   if(n+need-popcount(dest)>cap)break;
   int y=ix(dest);if(twin(y,prev))continue;prev|=bt(y);
   if(n+need-1<=cap){
    int old=n;edge(x,y);for(int j=1;j<need;j++)edge(x,n++);walk();while(n>old)edge(x,--n);edge(x,y);
   }
   if(need==2&&!stopped){M ys=valid<1>(y,dest,bt(x)),prior=0;while(ys&&!stopped){
     int u=ix(ys);if(twin(u,prior))continue;prior|=bt(u);
     if((a[y]&bt(u))&&popcount(a[y])>=3&&popcount(a[u])>=3)continue;
     edge(x,y);edge(x,u);walk();edge(x,u);edge(x,y);
   }}
  }
 }
};
int main(int argc,char**argv){
 if(argc!=5)return 2;int cap=atoi(argv[1]),start=atoi(argv[2]),stop=atoi(argv[3]);uint64_t budget=strtoull(argv[4],nullptr,10);
 if(cap<6||cap>50||start<0||start>stop||!budget)return 2;
 uint64_t total=0;for(int d=start;d<=min(stop,cap-5);d++)for(int p=0;p<=(d>0);p++)for(int q=p;q<=(d>0);q++){
  auto t=clock();Search s(cap,d,p,q,budget);s.walk();total+=s.nodes;
  cout<<(s.stopped==2?"FOUND":s.stopped?"CAPPED":"EXHAUSTED")<<" bound "<<cap<<" dist "<<d<<" labels "<<p<<q<<" nodes "<<s.nodes<<" geometry "<<s.geometry<<" cpu "<<double(clock()-t)/CLOCKS_PER_SEC<<endl;if(s.stopped)return s.stopped;
 }rusage r;getrusage(RUSAGE_SELF,&r);cout<<"complete nodes "<<total<<" rss "<<r.ru_maxrss<<endl;
}
