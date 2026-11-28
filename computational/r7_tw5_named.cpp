// A connected piece is represented by its vertex set C. Its bag before
// the next split is the open neighborhood of C in the original graph.
#include "r4_direct_heap.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
#include <sys/resource.h>
using Mask=std::uint64_t;
Mask bit(int i){return Mask(1)<<i;}
int first(Mask m){return std::countr_zero(m);}
struct Limit{};
struct Solver{
    int n=0,k=0;
    Mask all=0;
    std::array<Mask,63> adj{};
    std::unordered_map<Mask,signed char> memo;
    std::vector<Mask> failed;
    std::size_t failures=0;
    std::size_t slot(Mask x)const{
        Mask h=x;h^=h>>30;h*=0xbf58476d1ce4e5b9ULL;h^=h>>27;
        auto i=(h^(h>>31))&(failed.size()-1);
        while(failed[i] && failed[i]!=x)i=(i+1)&(failed.size()-1);
        return i;
    }
    unsigned long long attempts=0;
    Mask neighbors(Mask s)const{
        Mask out=0;
        for(Mask a=s;a;a&=a-1)out|=adj[first(a)];
        return out&~s;
    }
    std::vector<Mask> components(Mask s)const{
        std::vector<Mask> parts;
        while(s){
            Mask seen=0,front=s&-s;
            while(front){
                seen|=front;s&=~front;
                front=neighbors(front)&s;
            }
            parts.push_back(seen);
        }
        return parts;
    }
    bool solve(Mask s){
        if(!s)return true;
        if(auto it=memo.find(s);it!=memo.end())return it->second>=0;
        if(failed[slot(s)])return false;
        if(failures>=failed.size()*4/5)throw Limit{};
        Mask boundary=neighbors(s);
        if(std::popcount(boundary)>k)return false;
        std::vector<std::pair<int,int>> choices;
        for(Mask a=s;a;a&=a-1){
            int v=first(a); int score=std::popcount(adj[v]&boundary)*4-std::popcount(adj[v]&s);
            choices.emplace_back(-score,v);
        }
        std::sort(choices.begin(),choices.end());
        for(auto [score,v]:choices){
            ++attempts;
            Mask rem=s^bit(v);
            // If a single remaining component still sees all previous terminals
            // and v at a full boundary, this split is impossible.
            auto parts=components(rem);
            bool ok=true;for(Mask x:parts)if(std::popcount(neighbors(x))>k){ok=false;break;}
            if(!ok)continue;
            for(Mask x:parts)if(!solve(x)){ok=false;break;}
            if(ok){memo[s]=v;return true;}
        }
        failed[slot(s)]=s;++failures;return false;
    }
    void order(Mask s,std::vector<int>& out)const{
        if(!s)return;int v=memo.at(s);
        for(Mask c:components(s^bit(v)))order(c,out);
        out.push_back(v);
    }
    int checkOrder(const std::vector<int>& order)const{
        auto a=adj;Mask live=all;int width=0;
        for(int v:order){if(!(live&bit(v)))throw std::runtime_error("bad order");
            Mask b=a[v]&live; width=std::max(width,std::popcount(b));live^=bit(v);
            for(Mask m=b;m;m&=m-1){int w=first(m);a[w]|=b&~bit(w);}
        }
        if(live)throw std::runtime_error("short order");return width;
    }
    void cycles(int upto,std::array<long long,9>& hist)const{
        for(int r=0;r<n;r++){
            auto dfs=[&](auto&& self,int u,Mask used,int d,int second)->void{
                if(d>=3&&u>second&&(adj[u]&bit(r)))hist[d]++;
                if(d==upto)return;
                for(Mask a=adj[u]&~used&~(bit(r+1)-1);a;a&=a-1){
                    int v=first(a);self(self,v,used|bit(v),d+1,d==1?v:second);
                }
            };dfs(dfs,r,bit(r),1,-1);
        }
    }
};
int main(int argc,char** argv){
    std::ifstream f(argv[1]);std::string name;int n,m;
    while(f>>name>>n>>m){
        Solver s;s.n=n;if(n>=63)return 2;s.all=bit(n)-1;
        while(m--){int a,b;f>>a>>b;s.adj[a]|=bit(b);s.adj[b]|=bit(a);}
        if(argc>2&&name!=argv[2])continue;
        std::array<long long,9> hist{};s.cycles(8,hist);
        std::cout<<name<<" cycles3to8";for(int i=3;i<=8;i++)std::cout<<" "<<hist[i];std::cout<<std::endl;
        for(s.k=3;s.k<=14;s.k++){
            s.memo.clear();s.failed.assign(1u<<(s.k>=7?23:s.k>=5?21:17),0);s.failures=0;s.attempts=0;bool ok=false;bool cut=false;auto start=std::clock();
            try{ok=s.solve(s.all);}catch(const Limit&){cut=true;}catch(const std::bad_alloc&){cut=true;}
            rusage usage{};getrusage(RUSAGE_SELF,&usage);
            std::cout<<name<<" width "<<s.k<<" feasible "<<(cut?-1:int(ok))<<" states "<<(s.memo.size()+s.failures)<<" tests "<<s.attempts<<" cpu "<<double(std::clock()-start)/CLOCKS_PER_SEC<<" rss "<<usage.ru_maxrss;
            if(ok){std::vector<int> order;s.order(s.all,order);
                std::cout<<" checked "<<s.checkOrder(order)<<" order";for(int v:order)std::cout<<" "<<v;}
            std::cout<<std::endl;if(ok)break;
        }
    }
}
