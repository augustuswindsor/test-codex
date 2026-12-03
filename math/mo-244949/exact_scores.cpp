#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

// Each cached interval bounds the exact minimax score under this empty mask and
// these two endpoints. Different play histories reaching it have identical moves.
using U64 = std::uint64_t;
struct Cell { U64 empty=~U64(0); int a=-1,b=-1,lower=0,upper=63; };

class Game {
    int h, w, n;
    std::vector<U64> adjacent;
    std::vector<Cell> table;
    int value(U64 empty, int a, int b, int alpha, int beta) {
        ++calls;
        if(a>b) std::swap(a,b);
        const U64 m=(empty^((U64(a)<<6)|b))*UINT64_C(11400714819323198485);
        const size_t slot=((m>>32)^m)&(table.size()-1);
        const Cell old=table[slot];
        const bool same=old.empty==empty && old.a==a && old.b==b;
        if(same) {
            if(old.lower==old.upper) return old.lower;
            if(old.lower>=beta) return old.lower;
            if(old.upper<=alpha) return old.upper;
            alpha=std::max(alpha,old.lower);beta=std::min(beta,old.upper);
        }
        const int alpha0=alpha,beta0=beta;
        const int lines=n-std::popcount(empty)-1;
        const bool maximize=(lines%2==0);
        int best=maximize ? -1 : n;
        bool moved=false;
        for(int side=0;side<2 && alpha<beta;++side){
            int from=side?b:a, other=side?a:b;
            U64 legal=adjacent[from]&empty;
            while(legal && alpha<beta) {
                const int q=63-std::countl_zero(legal);
                const U64 bit=U64(1)<<q;legal^=bit;
                int v=value(empty^bit,other,q,alpha,beta);
                moved=true;
                if(maximize){best=std::max(best,v);alpha=std::max(alpha,best);}
                else{best=std::min(best,v);beta=std::min(beta,best);}
            }
        }
        if(!moved) best=lines;
        Cell fresh{empty,a,b,same?old.lower:0,same?old.upper:n-1};
        if(!moved || (alpha0<best && best<beta0))fresh.lower=fresh.upper=best;
        else if(best<=alpha0) fresh.upper=std::min(fresh.upper,best);
        else fresh.lower=std::max(fresh.lower,best);
        if(fresh.upper<fresh.lower)throw std::runtime_error("inconsistent minimax bounds");
        table[slot]=fresh;
        return best;
    }
    std::pair<int,int> rep(int a, int b)const{
        std::pair<int,int> best{n,n};
        for(int mirror=0;mirror<4;++mirror) for(int swap=0;swap<1+(h==w);++swap){
            auto move=[&](int v){int i=v/w,j=v%w;if(swap)std::swap(i,j);
                return ((mirror&1)?h-1-i:i)*w+((mirror&2)?w-1-j:j);};
            int i=move(a),j=move(b);best=std::min(best,std::pair{std::min(i,j),std::max(i,j)});
        }
        return best;
    }
public:
    U64 calls=0;
    Game(int rows,int cols):h(rows),w(cols),n(rows*cols),adjacent(n),table(1<<21) {
        for(int i=0;i<n;++i) for(int j=0;j<n;++j)
            if(std::abs(i/w-j/w)+std::abs(i%w-j%w)==1) adjacent[i]|=U64(1)<<j;
    }
    void print(){
        std::map<std::pair<int,int>,int> openings;
        for(int i=0;i<n;++i)for(int j=i+1;j<n;++j) if((adjacent[i]>>j)&1)++openings[rep(i,j)];
        int largest=0;std::cout<<"rows,cols,a,b,multiplicity,value\n";
        for(auto [edge,k]:openings){
            auto [a,b]=edge;
            auto empty=((U64(1)<<n)-1)^(U64(1)<<a)^(U64(1)<<b);
            int exact=value(empty,a,b,-1,n);
            largest=std::max(largest,exact);
            std::cout<<h<<','<<w<<','<<a<<','<<b<<','<<k<<','<<exact<<'\n'<<std::flush;
        }
        std::cerr<<"value="<<largest<<" calls="<<calls<<"\n";
    }
};
int main(int argc,char** argv){
    if(argc!=3)return 2;
    int h=std::atoi(argv[1]),w=std::atoi(argv[2]);
    if(h<1||w<1||h*w<2||h*w>62)return 2;
    Game(h,w).print();
}
