// Construct larger witnesses by exchanging thin modular residue classes.
// Only the emitted list needs to be trusted as input to an independent verifier.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using Set=std::vector<int>;
int rem(int x,int p){int r=x%p;return r<0?r+p:r;}
struct Mod{
    int p,holes,missing=-1,min_nonempty=0;
    std::vector<int> counts,small_classes;
    explicit Mod(int m):p(m),holes(m),counts(m,0){}
    void add(int x){
        if(!counts[rem(x,p)]++){
            --holes;
            if(holes==1)missing=static_cast<int>(std::find(counts.begin(),counts.end(),0)-counts.begin());
        }
    }
};
struct Search{
    int gap,cap;
    Set primes,best;
    std::mt19937_64 rnd;
    std::string output;
    Search(int g,int c,uint64_t seed,std::string out):gap(g),cap(c),rnd(seed),output(std::move(out)){
        for(int p=2;p<=c;++p){bool good=true;for(int q:primes){if(q*q>p)break;if(p%q==0){good=false;break;}}if(good)primes.push_back(p);}
    }
    std::vector<Mod> model(const Set& h){
        std::vector<Mod> m;m.reserve(primes.size());
        for(int p:primes){m.emplace_back(p);auto& row=m.back();for(int v:h)row.add(v);if(!row.holes)throw std::logic_error("not admissible");}
        return m;
    }
    void save(const Set& h){
        if(h.size()<=best.size())return;
        best=h;int low=best.front();for(int& x:best)x-=low;
        std::ofstream f(output);for(int x:best)f<<x<<'\n';
        if(!f)throw std::runtime_error("save failed");
        std::cout<<"witness "<<best.size()<<" span "<<best.back()<<std::endl;
    }
    void saturate(Set& h){
        auto m=model(h);
        while(true){
            int a=h.front()-gap,b=h.back()+gap;
            std::vector<char> allow(b-a+1,true);
            for(int x:h)allow[x-a]=false;
            for(const auto& p:m)if(p.holes==1){
                for(int x=a+rem(p.missing-a,p.p);x<=b;x+=p.p)allow[x-a]=false;
            }
            Set options;for(int x=a;x<=b;++x)if(allow[x-a])options.push_back(x);
            std::shuffle(options.begin(),options.end(),rnd);
            bool expanded=false;
            for(int x:options){
                if(static_cast<int>(h.size())>=cap)throw std::logic_error("increase verification cap");
                bool legal=true;for(auto& p:m)if(p.holes==1 && rem(x,p.p)==p.missing){legal=false;break;}
                if(legal){h.push_back(x);for(auto& p:m)p.add(x);if(x<a+gap||x>b-gap)expanded=true;}
            }
            std::sort(h.begin(),h.end());
            if(!expanded)break;
        }
    }
    Set move(const Set& h,int budget){
        auto m=model(h);
        int a=h.front()-gap,b=h.back()+gap;
        std::vector<char> impossible(b-a+1,false);
        std::vector<std::vector<int>> blockers(b-a+1);
        for(int x:h)impossible[x-a]=true;
        for(int i=0;i<static_cast<int>(m.size());++i){
            auto& row=m[i];if(row.holes!=1)continue;
            row.min_nonempty=1000000;
            for(int j=0;j<row.p;++j)if(row.counts[j]){
                row.min_nonempty=std::min(row.min_nonempty,row.counts[j]);
                if(row.counts[j]<=budget)row.small_classes.push_back(j);
            }
            for(int x=a+rem(row.missing-a,row.p);x<=b;x+=row.p){
                if(row.min_nonempty>budget)impossible[x-a]=true;
                else blockers[x-a].push_back(i);
            }
        }
        Set sites;
        for(int x=a;x<=b;++x){
            if(impossible[x-a]||blockers[x-a].empty())continue;
            int lower=0;
            for(int i:blockers[x-a])lower+=m[i].min_nonempty;
            if(lower<=2*budget)sites.push_back(x);
        }
        std::shuffle(sites.begin(),sites.end(),rnd);
        for(int x:sites){
            std::vector<char> erase(h.size());int drops=0;
            auto blockers_x=blockers[x-a];std::shuffle(blockers_x.begin(),blockers_x.end(),rnd);
            for(int i:blockers_x){
                auto& row=m[i];int min_extra=budget+1;std::vector<int> choices;
                // Account for points already deleted in another congruence class.
                std::vector<int> extra=row.counts;
                for(size_t j=0;j<h.size();++j)if(erase[j])--extra[rem(h[j],row.p)];
                for(int r:row.small_classes)min_extra=std::min(min_extra,extra[r]);
                int allowance=std::min(budget-drops,min_extra+int(rnd()%3==0));
                for(int r:row.small_classes)if(extra[r]<=allowance)choices.push_back(r);
                if(choices.empty()){drops=budget+1;break;}
                int r=choices[rnd()%choices.size()];
                for(size_t j=0;j<h.size();++j)if(!erase[j] && rem(h[j],row.p)==r){erase[j]=true;++drops;}
            }
            if(drops>budget)continue;
            Set candidate;candidate.reserve(h.size()+1);
            for(size_t j=0;j<h.size();++j)if(!erase[j])candidate.push_back(h[j]);
            candidate.insert(std::lower_bound(candidate.begin(),candidate.end(),x),x);
            size_t start=0,lo=0,hi=0;
            for(size_t j=1;j<=candidate.size();++j)if(j==candidate.size()||candidate[j]-candidate[j-1]>gap){
                if(j-start>hi-lo){lo=start;hi=j;}start=j;
            }
            if(static_cast<int>(h.size())-static_cast<int>(hi-lo)>budget)continue;
            Set next(candidate.begin()+lo,candidate.begin()+hi);saturate(next);return next;
        }
        return h;
    }
    void solve(Set initial,int iterations){
        if(initial.empty()||!std::is_sorted(initial.begin(),initial.end()))throw std::invalid_argument("input");
        for(size_t i=1;i<initial.size();++i)if(initial[i]<=initial[i-1]||initial[i]-initial[i-1]>gap)throw std::invalid_argument("gap");
        saturate(initial);save(initial);Set cur=initial;
        for(int i=0;i<iterations;++i){
            if(i%60==0)cur=best;
            int budget=(i%60<8)?8+int(rnd()%6):1+int(rnd()%7);
            Set next=move(cur,budget);
            save(next);
            if(next.size()>=cur.size() || (next.size()+8>=best.size() && rnd()%4==0))cur=std::move(next);
        }
    }
};
int main(int argc,char** argv){
    if(argc!=7){std::cerr<<"Usage: improve_witness GAP PRIME_CAP ITERATIONS SEED INPUT OUTPUT\n";return 2;}
    Search s(std::stoi(argv[1]),std::stoi(argv[2]),std::stoull(argv[4]),argv[6]);
    std::ifstream f(argv[5]);Set h;int n;while(f>>n)h.push_back(n);
    s.solve(h,std::stoi(argv[3]));
}
