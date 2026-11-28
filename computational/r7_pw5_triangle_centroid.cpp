// Detect a six-clique centroid by closure of arbitrarily many small, rooted
// pieces on its six five-faces. The other centroid case is two five-face
// pieces, enumerated by r7_pw5_triangle_twjoin.cpp.
#define main original_tw5_main
#include "r7_tw5_transfer.cpp"
#undef main
struct Center:Transfer{
 using Transfer::Transfer;
 std::map<int,std::vector<int>> degreeMasks;
 long long maskCount=0,bagCount=0;
 bool testRoot(const State&s){
   ++bagCount;int key=0;for(int i=0;i<6;i++)key|=int(s.degree[i])<<(2*i);
   if(!degreeMasks.contains(key)){
    auto& v=degreeMasks[key];for(int x=0;x<(1<<15);x++){
     auto d=s.degree;int pos=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,pos++)if(x>>pos&1){++d[i];++d[j];}
     if(*std::min_element(d.begin(),d.end())<3)continue;
     bool minimal=true;pos=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,pos++)if((x>>pos&1)&&d[i]>3&&d[j]>3)minimal=false;
     if(minimal)v.push_back(x);
    }
   }
   for(int mask:degreeMasks.at(key)){
    ++maskCount;State h=s;bool safe=true;int pos=0;
    for(int i=0;i<6&&safe;i++)for(int j=i+1;j<6&&safe;j++,pos++)if(mask>>pos&1)safe=edge(h,i,j,six);
    if(safe)return true;
   }return false;
 }
 void sixCenters(int maxOrder){
   int weight=maxOrder-5,small=(weight-1)/3;Catalogue bag(maxOrder);add(bag,six,{},0,{});
   struct Atom{State state;int pid;Perm perm;};std::vector<std::vector<Atom>> atoms(small+1);
   for(int k=1;k<=small;k++)for(int id:P.layers[k]){
    State atom=*P.state[id];for(auto&[shape,w]:atom.row)shape=lift[shape];
    std::map<State,Perm> unique;for(int r=0;r<(int)six.perms.size();r++)unique.try_emplace(six.rotate(atom,r),six.perms[r]);
    for(auto&[s,p]:unique)atoms[k].push_back({s,id,p});
   }
   for(int cost=0;cost<=maxOrder-6;cost++){
    if(cost)for(int k=1;k<=std::min(small,cost);k++)for(int left:bag.layers[cost-k])for(auto&a:atoms[k]){
      tick();State out;if(!merge(*bag.state[left],a.state,six,out))continue;
      int id=add(bag,six,out,cost,{2,left,a.pid,0,a.perm});
      if(id>=0&&bag.state.size()>100000)throw Bounds("six bag state cap");
    }
    for(int id:bag.layers[cost])if(testRoot(*bag.state[id])){
      std::cout<<"CENTROID POSITIVE at "<<cost+6<<" root_id "<<id<<"\n";return;
    }
    std::cout<<"six_order "<<cost+6<<" new "<<bag.layers[cost].size()<<" total_bags "<<bagCount<<" degree_masks "<<maskCount<<" accepted 0"<<std::endl;
   }
   std::cout<<"six_centers_through "<<maxOrder<<" max_piece_cost "<<small<<" bag_states "<<bag.state.size()<<" accepted 0"<<std::endl;
 }
};
int main(int argc,char**argv){
 if(argc!=2)return 2;int bound=std::stoi(argv[1]);if(bound>30||bound<25)return 2;
 int prefix=(2*(bound-5)+2)/3;
 Center t(8,8|16|256,prefix,90000,4000000000ll,"/tmp/r7_pw5_centroid");
 t.run();if(t.found)return 2;
 if(t.stop!="order"&&t.stop!="fixed"){std::cerr<<"ERROR: incomplete prefix (stop="<<t.stop<<")\n";return 2;}
 t.sixCenters(bound);
 rusage r;getrusage(RUSAGE_SELF,&r);std::cout<<"cpu "<<double(std::clock())/CLOCKS_PER_SEC<<" rss "<<r.ru_maxrss<<" heap "<<direct_heap::peak<<std::endl;
}
