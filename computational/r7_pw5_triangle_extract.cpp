// Export replayable original edge sets and exact five-boundary signatures
// from the unrestricted rooted-width-five catalogue.
#define main original_tw5_main
#include "r7_tw5_transfer.cpp"
#undef main
int main(int argc,char**argv){
 if(argc!=4)return 2;
 int cost=std::stoi(argv[1]),cap=std::stoi(argv[2]);Transfer t(8,8|16|256,cost,cap,3000000000ll,"/tmp/r7_pw5_triangle_extract");
 t.run();
 if(t.stop!="order"&&t.stop!="fixed"){std::cerr<<"ERROR: incomplete prefix (stop="<<t.stop<<")\n";return 2;}
 std::ofstream f(argv[3]);int count=0;
 for(int k=0;k<(int)t.P.layers.size();k++)for(int id:t.P.layers[k]){
  auto&s=*t.P.state[id];int fresh=5;std::vector<std::pair<int,int>> es;
  t.rebuild(false,id,{0,1,2,3,4,5},fresh,es);if(fresh!=5+k)abort();
  f<<k<<" "<<id;for(int j=0;j<5;j++)f<<" "<<int(s.degree[j]);f<<" "<<s.row.size();
  for(auto [ix,weight]:s.row){int shape=0;for(int j=0;j<5;j++)shape|=int(t.five.shape[ix][j])<<(3*j);f<<" "<<shape<<" "<<weight;}
  f<<" "<<es.size();for(auto [a,b]:es)f<<" "<<a+64*b;f<<"\n";count++;
 }
 std::cerr<<"exported "<<count<<"\n";return 0;
}
