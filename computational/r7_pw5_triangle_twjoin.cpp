// Try arbitrary pairs of rooted-width-five pieces at a common five-clique.
#define R7_CENTER_EMBED
#include "r7_pw5_center.cpp"
int main(int argc,char**argv){
 if(argc!=4)return 2;target=8;prohibited=8|16|256;keep=255;initShapes();initRoot();
 ifstream in(argv[1]);int maxOrder=atoi(argv[2]),cost,id,nrow,m,last=-1;
 Atlas a(80000);vector<int> cut;vector<vector<pair<int,int>>> local;vector<int> size,original;
 while(in>>cost>>id){while(last<cost){cut.push_back(a.nodes.size());last++;}
  State s;for(auto&d:s.d){int x;in>>x;d=x;}in>>nrow;
  while(nrow--){int k,w;in>>k>>w;Shape x{};for(int i=0;i<W;i++)x[i]=k>>(3*i)&7;s.pol[indexOf.at(x)]=w;}
  in>>m;vector<pair<int,int>> pairs;for(int i=0,e;i<m;i++){in>>e;pairs.emplace_back(e%64,e/64);}
  a.nodes.push_back({s,-1,-1,0,0});local.push_back(std::move(pairs));size.push_back(cost);original.push_back(id);
 }
 cut.push_back(a.nodes.size());
 int reqPrefix=(2*(maxOrder-5)+2)/3;
 if(last<reqPrefix){cerr<<"ERROR: catalogue max cost "<<last<<" < required prefix "<<reqPrefix<<" for order "<<maxOrder<<"\n";return 2;}
 CenterCheck c;bool found=false;
 for(int n=5;n<=maxOrder&&!found;n++){
  for(int l=0;l<=last && 2*l<=n-5&&!found;l++){int r=n-5-l;if(r>last)continue;
   found=c.findWith(a,cut[l],cut[l+1],cut[r],cut[r+1],[&](int left,int k,int right,int mask){
    ofstream out(argv[3]);vector<pair<int,int>> es;for(auto[u,v]:local[left]){
      int b=u<5?maps[k].perm[u]:u,d=v<5?maps[k].perm[v]:v;es.emplace_back(b,d);}
    for(auto[u,v]:local[right])es.emplace_back(u<5?u:u+l,v<5?v:v+l);
    for(int i=0;i<10;i++)if(mask>>i&1)es.push_back(edges[i]);
    out<<n<<" "<<es.size()<<"\n";for(auto[u,v]:es)out<<u<<" "<<v<<"\n";
    cout<<"witness "<<n<<" left "<<original[left]<<" right "<<original[right]<<" perm "<<k<<" rootmask "<<mask<<endl;
   });
  }
  cout<<"order "<<n<<" orientations "<<c.orientations<<" surviving_pairs "<<c.candidates<<" root_masks "<<c.rootMasks<<" found "<<found<<endl;
 }
 rusage ru;getrusage(RUSAGE_SELF,&ru);cout<<"cpu "<<double(clock())/CLOCKS_PER_SEC<<" rss "<<ru.ru_maxrss<<" heap "<<direct_heap::peak<<endl;
}
