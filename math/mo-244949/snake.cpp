#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <memory>
#include <stdexcept>
#include <utility>
#include <vector>

using Bits = std::uint64_t;
struct Entry { Bits key=0; bool result=false; };
struct Solver {
    int rows, cols, target;
    std::vector<Bits> neighbors;
    std::vector<Entry> cache;
    Bits visits=0, hits=0;
    Solver(int r, int c, int t):rows(r),cols(c),target(t),neighbors(r*c),cache(1<<21) {
        for (int v=0;v<r*c;++v) {
            int x=v/c, y=v%c;
            if(x) neighbors[v]|=Bits(1)<<(v-c);
            if(x+1<r) neighbors[v]|=Bits(1)<<(v+c);
            if(y) neighbors[v]|=Bits(1)<<(v-1);
            if(y+1<c) neighbors[v]|=Bits(1)<<(v+1);
        }
    }
    static Bits mix(Bits n) {
        n ^= n>>30; n *= UINT64_C(0xbf58476d1ce4e5b9);
        n ^= n>>27; n *= UINT64_C(0x94d049bb133111eb);
        return n^(n>>31);
    }
    bool reaches(Bits used, int u, int v, int length) {
        ++visits;
        if(length>=target) return true;
        if(u>v)std::swap(u,v);
        const Bits key=(used<<12)|(Bits(u)<<6)|Bits(v);
        const std::size_t slot=mix(key)&(cache.size()-1);
        if(cache[slot].key==key){++hits;return cache[slot].result;}
        const bool snake=(length%2==0);
        bool answer=!snake, has_move=false;
        for(int side=0;side<2;++side){
            const int from=side?v:u, other=side?u:v;
            Bits options=neighbors[from]&~used;
            while(options){
                const int next=std::countr_zero(options);
                options&=options-1;has_move=true;
                const bool child=reaches(used|(Bits(1)<<next),next,other,length+1);
                if(child==snake){answer=snake;goto done;}
            }
        }
        if(!has_move)answer=false;
        done: cache[slot]={key,answer};
        return answer;
    }
    std::pair<int,int> canonical(int u,int v) const {
        auto best=std::minmax(u,v);
        std::pair<int,int> res={best.first,best.second};
        for(int flip=0;flip<(rows==cols?8:4);++flip){
            auto transform=[&](int j) {
                int x=j/cols,y=j%cols;
                if(flip&1)x=rows-1-x;if(flip&2)y=cols-1-y;
                if(flip&4)std::swap(x,y);return x*cols+y;
            };
            int a=transform(u),b=transform(v);
            res=std::min(res,std::pair{std::min(a,b),std::max(a,b)});
        }
        return res;
    }
};
int main(int argc,char** argv) {
    if(argc!=5){std::cerr<<"snake ROWS COLS MIN_LINES MAX_LINES\n";return 2;}
    int r=std::atoi(argv[1]),c=std::atoi(argv[2]),lo=std::atoi(argv[3]),hi=std::atoi(argv[4]);
    if(r<1 || c<1 || r*c>51 || lo<1 || hi<lo)return 2;
    for(int t=lo;t<=hi;++t){
        Solver game(r,c,t);
        std::map<std::pair<int,int>,int> orbits;
        for(int u=0;u<r*c;++u){
            Bits ns=game.neighbors[u];
            while(ns){int v=std::countr_zero(ns);ns&=ns-1;if(u<v)++orbits[game.canonical(u,v)];}
        }
        int winning=0;
        std::cout<<"threshold="<<t<<" board="<<r<<"x"<<c<<"\n";
        for(auto [uv,count]:orbits){
            auto [u,v]=uv;
            bool yes=game.reaches((Bits(1)<<u)|(Bits(1)<<v),u,v,1);
            if(yes)winning+=count;
            std::cout<<"  "<<u<<","<<v<<" orbit="<<count<<" reaches="<<yes<<"\n";
        }
        std::cout<<"winning_openings="<<winning<<" edges="<<r*(c-1)+c*(r-1)
                 <<" visits="<<game.visits<<" cache_hits="<<game.hits<<"\n"<<std::flush;
    }
}
