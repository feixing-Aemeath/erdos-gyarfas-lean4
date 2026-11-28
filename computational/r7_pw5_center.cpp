// Balanced split of a smooth width-five path at the five shared vertices.
// Every possible minimum counterexample uses cheapest representatives on both sides.
#define R7_PW5_SHORT
#define R7_PW5_EMBED
#include <cstdint>
#include "r7_pw5_transfer.cpp"
struct CenterCheck{
 int glue[P][P];unsigned char sums[256][256];long long merges=0,candidates=0,orientations=0,rootMasks=0;
 CenterCheck(){
  for(int x=0;x<256;x++)for(int y=0;y<256;y++){unsigned all=0;for(unsigned b=x;b;b&=b-1)all|=unsigned(y)<<countr_zero(b);sums[x][y]=all&255;}
  for(int i=0;i<P;i++)for(int j=0;j<P;j++){auto a=shapes[i],b=shapes[j];bool conflict=false;
   for(int z=0;z<W;z++)if((a[z]==7&&b[z])||(b[z]==7&&a[z]))conflict=true;
   if(conflict){glue[i][j]=-1;continue;}
   for(int z=0;z<W;z++)if(b[z]==7)a[z]=7;
   int status=0;
   for(int z=0;z<W;z++)if(b[z]>z+1&&b[z]!=7){if(status){status=-1;break;}status=join(a,z,b[z]-1);}
   glue[i][j]=status<0?-1:status>0?-2:indexOf.at(a);
  }
 }
 int test(const State& a,const State& b){
  ++merges;State c;
  for(int i=0;i<W;i++)c.d[i]=min(3,int(a.d[i])+b.d[i]);
  for(int i=0;i<P;i++)if(a.pol[i])for(int j=0;j<P;j++)if(b.pol[j]){
   int z=glue[i][j];if(z==-1)continue;
   if(z==-2){for(unsigned f=a.pol[i];f;f&=f-1)if((unsigned(b.pol[j])<<countr_zero(f))&prohibited)return -1;}
   else c.pol[z]|=sums[a.pol[i]][b.pol[j]];
  }
  for(int m:eligible[code(c.d)]){rootMasks++;if(!anyBad(c,roots[m].bad))return m;}
  return -1;
 }
 struct Test{int shape,len,pop;vector<Long> blocked;};
 vector<Test> prep(const Atlas& a,int l,int r){
  vector<Test> ts;
  for(int i=0;i<P;i++)for(int len=2;len<=6;len++){
    vector<pair<int,unsigned>> terms;
    for(int j=0;j<P;j++)if(glue[i][j]==-2)terms.emplace_back(j,prohibited>>len);
    if(terms.empty())continue;
    Test t{i,len,0,vector<Long>((r-l+63)/64)};
    for(int id=l;id<r;id++)for(auto[j,mask]:terms)if(a.nodes[id].s.pol[j]&mask){
      t.blocked[(id-l)/64]|=1ull<<((id-l)%64);++t.pop;break;}
    if(t.pop)ts.push_back(std::move(t));
  }
  sort(ts.begin(),ts.end(),[](auto&a,auto&b){return a.pop>b.pop;});return ts;
 }
 static State orient(const State&s,int k){
  State t;for(int i=0;i<P;i++)t.pol[i]=s.pol[maps[k].src[i]];for(int i=0;i<W;i++)t.d[i]=s.d[maps[k].inv[i]];return t;
 }
 struct Piece{int order;vector<pair<int,int>>edges;vector<array<int,6>>bags;array<int,5> ports;};
 static Piece piece(const Atlas&a,int id){
  Piece g{W,{},{},{0,1,2,3,4}};vector<int> hist;for(;a.nodes[id].from>=0;id=a.nodes[id].from)hist.push_back(id);
  reverse(hist.begin(),hist.end());for(int i:hist){auto&n=a.nodes[i];auto&r=rules[n.rule];array<int,6>b;
   copy(g.ports.begin(),g.ports.end(),b.begin());b[W]=g.order++;g.bags.push_back(b);
   for(int j=0;j<W;j++)if(r.mask>>j&1)g.edges.emplace_back(b[r.u],b[j==r.u?W:j]);
   b[r.u]=b[W];for(int j=0;j<W;j++)g.ports[maps[n.perm].perm[j]]=b[j];
  }return g;
 }
 static void witness(const Atlas&a,int l,int perm,int r,int mask,const string&stem){
  auto g=piece(a,l),h=piece(a,r);vector<int> labels(h.order,-1);int fresh=g.order;
  for(int i=0;i<W;i++)labels[h.ports[maps[perm].perm[i]]]=g.ports[i];
  for(auto&v:labels)if(v<0)v=fresh++;
  for(auto[u,v]:h.edges)g.edges.emplace_back(labels[u],labels[v]);
  for(int j=0;j<10;j++)if(mask>>j&1)g.edges.emplace_back(labels[h.ports[edges[j].first]],labels[h.ports[edges[j].second]]);
  ofstream out(stem+".edges");out<<fresh<<" "<<g.edges.size()<<"\n";for(auto[u,v]:g.edges)out<<u<<" "<<v<<"\n";
  ofstream bags(stem+".bags");for(auto b:g.bags){for(int v:b)bags<<v<<" ";bags<<"\n";}
  for(auto v:g.ports)bags<<v<<" ";bags<<"\n";
  reverse(h.bags.begin(),h.bags.end());for(auto b:h.bags){for(int v:b)bags<<labels[v]<<" ";bags<<"\n";}
 }
 template<class Witness> bool findWith(const Atlas& a,int l0,int l1,int r0,int r1,Witness save){
  auto checks=prep(a,r0,r1);int words=(r1-r0+63)/64;
  for(int i=l0;i<l1;i++){
   for(int k=0;k<120;k++){
    auto x=orient(a.nodes[i].s,k);vector<const Long*> masks;orientations++;
    for(auto &t:checks)if(x.pol[t.shape]&(1<<t.len))masks.push_back(t.blocked.data());
    for(int j=0;j<words;j++){
     Long remaining=~0ull;for(auto p:masks){remaining&=~p[j];if(!remaining)break;}
     for(;remaining;remaining&=remaining-1){int id=r0+64*j+countr_zero(remaining);if(id>=r1)break;
      candidates++;auto m=test(x,a.nodes[id].s);if(m>=0){save(i,k,id,m);return true;}}
    }
   }
  }return false;
 }
};
#ifndef R7_CENTER_EMBED
int main(int argc,char**argv){
 if(argc!=3)return 2;int maxOrder=atoi(argv[1]);if(maxOrder<7||maxOrder>35)return 2;target=8;prohibited=(1ull<<4)|(1ull<<8);keep=255;
 initShapes();initRules();initRoot();initPerms();int depth=(maxOrder-W+1)/2;
 Atlas a(400000);State z;z.pol[0]=1;a.insert({z,-1,-1,0,0});vector<int> cut{0,1};
 for(int d=0;d<depth;d++){
  for(int i=cut[d];i<cut[d+1];i++){const State&s=a.nodes[i].s;for(int j=0;j<int(rules.size());j++){
    State t;if(!step(s,rules[j],t))continue;int k=canonical(t);a.insert({t,i,-1,uint8_t(j),uint8_t(k)});
    if(a.nodes.size()>=400000)abort();}}
  cut.push_back(a.nodes.size());
 }
 CenterCheck c;cout<<"prefix_depth "<<depth<<" states "<<a.nodes.size()<<endl;
 for(int n=W;n<=maxOrder;n++){int left=(n-W)/2,right=n-W-left;
  bool found=c.findWith(a,cut[left],cut[left+1],cut[right],cut[right+1],[&](int l,int k,int r,int m){c.witness(a,l,k,r,m,argv[2]);});
  cout<<"order "<<n<<" left_states "<<cut[left+1]-cut[left]<<" right_states "<<cut[right+1]-cut[right]<<" orientations "<<c.orientations
      <<" surviving_pairs "<<c.candidates<<" masks "<<c.rootMasks<<" found "<<found<<endl;
  if(found)break;
 }
 rusage ru;getrusage(RUSAGE_SELF,&ru);cout<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<" rss "<<ru.ru_maxrss<<" heap "<<direct_heap::peak<<endl;
}

#endif
