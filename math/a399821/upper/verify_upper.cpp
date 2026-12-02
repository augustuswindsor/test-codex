// Independently exclude threshold points after testing primes through a finite cutoff.
// This verifier starts with the entire period 19# and scans each surviving
// subsequence explicitly. It uses neither the beam search nor reflection symmetry.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

struct Verifier {
    int gap, limit, threshold;
    uint64_t nodes=0,period_roots=0;
    std::vector<int> primes;
    Verifier(int g,int last,int k):gap(g),limit(last),threshold(k){
        if (g<2 || g>24 || g%2 || last<19 || k<2) throw std::invalid_argument("invalid arguments");
        for(int x=23;x<=last;++x){
            bool prime=true;for(int d=2;d*d<=x;++d)if(x%d==0){prime=false;break;}
            if(prime)primes.push_back(x);
        }
    }
    // If some prime that hits every class has no allowable choice left then
    // this host cannot contain a threshold-size answer. Of the first few
    // violated primes, choose the one with the fewest viable classes.
    bool possible(const std::vector<int>& h,int start){
        ++nodes;
        int n=static_cast<int>(h.size());
        if(n<threshold)return false;
        std::vector<int> best;
        int best_index=-1, first=-1, inspected=0;
        for(int j=start;j<static_cast<int>(primes.size()) && primes[j]<=n;++j){
            int p=primes[j];std::vector<int> counts(p,0);std::vector<bool> blocked(p,false);
            for(int i=0;i<n;++i){
                int r=h[i]%p; ++counts[r];
                if(i>0 && i+1<n && i<threshold && n-1-i<threshold && h[i+1]-h[i-1]>gap)
                    blocked[r]=true;
            }
            if(std::find(counts.begin(),counts.end(),0)!=counts.end())continue;
            if(first<0)first=j;
            std::vector<int> choices;
            for(int r=0;r<p;++r)if(!blocked[r] && n-counts[r]>=threshold)choices.push_back(r);
            if(choices.empty())return false;
            if(best_index<0 || choices.size()<best.size()){
                best=std::move(choices);best_index=j;
            }
            if(best.size()==1 || ++inspected==4)break;
        }
        if(best_index<0)return true;
        int p=primes[best_index];
        int next=first+(best_index==first);
        std::vector<int> hmod(n);
        for(int i=0;i<n;++i)hmod[i]=h[i]%p;
        for(int r:best){
            std::vector<int> run;run.reserve(n);
            for(int i=0;i<n;++i)if(hmod[i]!=r){
                if(!run.empty() && h[i]-run.back()>gap){
                    if(static_cast<int>(run.size())>=threshold && possible(run,next))return true;
                    run.clear();
                    if(n-i<threshold)break;
                }
                run.push_back(h[i]);
            }
            if(static_cast<int>(run.size())>=threshold && possible(run,next))return true;
        }
        return false;
    }
    bool search(){
        constexpr int period=9699690;
        std::vector<bool> valid(period,true);
        for(int p:{2,3,5,7,11,13,17,19})for(int i=0;i<period;i+=p)valid[i]=false;
        std::vector<int> residues;
        for(int i=0;i<period;++i)if(valid[i])residues.push_back(i);
        int size=static_cast<int>(residues.size()), first=0;
        for(int i=1;i<size;++i)if(residues[i]-residues[i-1]>gap){first=i;break;}
        if(!first)throw std::logic_error("no break in initial wheel");
        std::vector<int> h;
        for(int i=first;i<first+size;++i){
            int x=residues[i%size]+(i>=size?period:0);
            if(!h.empty() && x-h.back()>gap){
                ++period_roots;
                if(static_cast<int>(h.size())>=threshold && possible(h,0))return true;
                h.clear();
            }
            h.push_back(x);
        }
        ++period_roots;
        return static_cast<int>(h.size())>=threshold && possible(h,0);
    }
};
int main(int argc,char** argv){
    if(argc!=4){std::cerr<<"Usage: verify_upper GAP PRIME_LIMIT EXCLUDED_SIZE\n";return 2;}
    auto t=std::chrono::steady_clock::now();
    Verifier v(std::atoi(argv[1]),std::atoi(argv[2]),std::atoi(argv[3]));
    bool possible=v.search();
    std::cout<<(possible?"POSSIBLE":"EXCLUDED")<<" gap="<<v.gap<<" cutoff="<<v.limit
             <<" threshold="<<v.threshold<<" period_roots="<<v.period_roots<<" nodes="<<v.nodes
             <<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<"\n";
    return possible?1:0;
}
