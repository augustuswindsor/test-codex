// Search the maximum length of an admissible prime-offset pattern with bounded gaps.
// Build: c++ -std=c++17 -O3 cluster_bounds.cpp -o cluster_bounds
// Find a witness: cluster_bounds beam GAP WIDTH SEED OUT [INITIAL_HOST]
// Compute a relaxed optimum: cluster_bounds upper GAP PRIME_LIMIT SEED OUT
// Test whether a cardinality is possible: cluster_bounds exclude GAP PRIME_LIMIT CARDINALITY OUT_IF_FOUND
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Pattern = std::vector<int>;
struct Interval { int source, first, end, residue, count; uint64_t tie; };

struct Search {
    int gap;
    int wheel = 1;
    int next_prime_index = 0;
    std::vector<int> primes;
    std::vector<Pattern> roots;
    Pattern best;
    uint64_t visits = 0;
    std::mt19937_64 rng;

    Search(int g, unsigned seed) : gap(g), rng(seed) {
        if (g < 2 || g > 24 || g % 2) throw std::invalid_argument("even gap 2 through 24 required");
        std::vector<int> initial_primes = {2,3,5,7,11,13,17,19};
        for (int p : initial_primes) {
            wheel *= p;
            ++next_prime_index;
            Pattern residues;
            for (int i=1; i<=wheel; ++i) if (std::gcd(i,wheel)==1) residues.push_back(i);
            const int count = static_cast<int>(residues.size());
            std::vector<int> cuts;
            for (int k=0; k<count; ++k) {
                int next = k+1<count ? residues[k+1] : residues[0]+wheel;
                if (next-residues[k]>gap) cuts.push_back(k);
            }
            if (cuts.empty()) continue;
            std::set<Pattern> distinct;
            for (size_t k=0; k<cuts.size(); ++k) {
                int a=cuts[k]+1, b=cuts[(k+1)%cuts.size()]+(k+1==cuts.size()?count:0);
                Pattern v;
                for (int i=a; i<=b; ++i) v.push_back(residues[i%count]+(i/count)*wheel);
                canonical(v);
                distinct.insert(std::move(v));
            }
            roots.assign(distinct.begin(),distinct.end());
            std::vector<bool> sieve(count+2,true);
            for (int i=2; i<=count+1; ++i) if (sieve[i]) {
                primes.push_back(i);
                if (i<=count/i) for(int j=i*i;j<=count+1;j+=i) sieve[j]=false;
            }
            break;
        }
        if (roots.empty()) throw std::runtime_error("no finite initial wheel");
    }

    static void canonical(Pattern& v) {
        int origin=v.front();
        for(int& x:v) x-=origin;
        int span=v.back();
        bool reflect=false;
        for(size_t i=0;i<v.size();++i) {
            int other=span-v[v.size()-1-i];
            if(v[i]!=other){reflect=other<v[i];break;}
        }
        if(reflect){std::reverse(v.begin(),v.end());for(int& x:v)x=span-x;}
    }

    // Return false when v already omits a class modulo p. Otherwise enumerate the
    // connected components left by each of the p possible deleted classes.
    template<class Emit>
    bool components(const Pattern& v, int p, int source, Emit emit) {
        const int size=static_cast<int>(v.size());
        if(p>size) return false;
        if(2*p<=gap) throw std::runtime_error("residue deletions could be adjacent");
        std::vector<int> first(p,0), skipped(p,0), residues(size), seen(p,0);
        int used=0;
        for(int i=0;i<size;++i){
            int r=v[i]%p; residues[i]=r;
            if(!seen[r]){seen[r]=1;++used;}
        }
        if(used<p) return false;
        for(int i=0;i<size;++i){
            int r=residues[i];
            if(i>0 && i+1<size && v[i+1]-v[i-1]>gap){
                int count=i-first[r]-skipped[r];
                if(count>0) emit(Interval{source,first[r],i,r,count,0});
                first[r]=i+1;skipped[r]=0;
            }else ++skipped[r];
        }
        for(int r=0;r<p;++r){
            int count=size-first[r]-skipped[r];
            if(count>0) emit(Interval{source,first[r],size,r,count,0});
        }
        return true;
    }

    static Pattern materialize(const Pattern& v, int p, const Interval& z) {
        Pattern out;out.reserve(z.count);
        for(int i=z.first;i<z.end;++i)
            if(z.residue<0 || v[i]%p!=z.residue) out.push_back(v[i]);
        if(static_cast<int>(out.size())!=z.count) throw std::logic_error("component size");
        canonical(out);return out;
    }

    Pattern beam(int width,int last) {
        auto current=roots;
        for(size_t j=next_prime_index;j<primes.size() && primes[j]<=last;++j) {
            int p=primes[j];
            std::vector<Interval> candidates;
            size_t max_size=0;
            for(size_t i=0;i<current.size();++i){
                const auto& v=current[i];max_size=std::max(max_size,v.size());
                bool split=components(v,p,static_cast<int>(i),[&](Interval z){
                    z.tie=rng();candidates.push_back(z);
                });
                if(!split)candidates.push_back({static_cast<int>(i),0,static_cast<int>(v.size()),-1,
                                                 static_cast<int>(v.size()),rng()});
            }
            if(max_size<static_cast<size_t>(p))break;
            std::sort(candidates.begin(),candidates.end(),[](const Interval& a,const Interval& b){
                return a.count!=b.count ? a.count>b.count : a.tie<b.tie;
            });
            std::set<Pattern> saved;
            std::vector<Pattern> next;
            for(const auto& z:candidates){
                Pattern v=materialize(current[z.source],p,z);
                if(saved.insert(v).second)next.push_back(std::move(v));
                if(static_cast<int>(next.size())==width)break;
            }
            current=std::move(next);
        }
        return *std::max_element(current.begin(),current.end(),[](const Pattern& a,const Pattern& b){return a.size()<b.size();});
    }

    void exhaust(const Pattern& v, size_t start, int last) {
        ++visits;
        if(v.size()<=best.size())return;
        for(size_t j=start;j<primes.size() && primes[j]<=last && primes[j]<=static_cast<int>(v.size());++j){
            int p=primes[j];
            std::vector<Interval> large;
            bool full=components(v,p,0,[&](Interval z){
                if(z.count>static_cast<int>(best.size()))large.push_back(z);
            });
            if(!full)continue;
            std::sort(large.begin(),large.end(),[](const Interval& a,const Interval& b){return a.count>b.count;});
            for(const auto& z:large){
                if(z.count<=static_cast<int>(best.size()))break;
                exhaust(materialize(v,p,z),j+1,last);
            }
            return;
        }
        best=v;
    }

    // For a target cardinality, discard a modular choice if none of its
    // connected components is long enough. Across primes the surviving sites
    // must lie in the intersection of the unions of these components.
    bool reaches(const Pattern& h,size_t start,int last,int target) {
        ++visits;const int n=static_cast<int>(h.size());
        if(n<target)return false;
        struct Group {size_t j;std::vector<Interval> options;};
        std::vector<Group> groups;size_t first=start;
        std::vector<char> forced(n,0);bool has_forced=false;
        for(size_t j=start;j<primes.size() && primes[j]<=last && primes[j]<=n;++j){
            int p=primes[j];std::vector<Interval> choices;
            bool covered=components(h,p,0,[&](Interval z){if(z.count>=target)choices.push_back(z);});
            if(!covered)continue;
            if(choices.empty())return false;
            if(groups.empty())first=j;
            if(choices.size()==1)return reaches(materialize(h,p,choices.front()),first+(first==j),last,target);
            if(n<2*target && choices.size()<static_cast<size_t>(p)){
                // At any index, intervals belonging to the same deleted
                // residue are disjoint. With two overlapping intervals at
                // least one therefore retains this index; with one interval
                // we must also test that its deleted residue isn't the site's.
                std::vector<int> delta(n+1), labels(n+1);
                for(const auto& z:choices){
                    ++delta[z.first];--delta[z.end];labels[z.first]^=z.residue;labels[z.end]^=z.residue;
                }
                int cover=0,label=0;
                for(int i=0;i<n;++i){
                    cover+=delta[i];label^=labels[i];
                    if(!cover || (cover==1 && h[i]%p==label)){forced[i]=1;has_forced=true;}
                }
            }
            groups.push_back({j,std::move(choices)});
            if(groups.size() >= (n-target<140?14u:5u)) break;
        }
        if(groups.empty()){best=h;return true;}
        if(has_forced){
            if(n-std::accumulate(forced.begin(),forced.end(),0)<target)return false;
            Pattern run;
            for(int i=0;i<n;++i)if(!forced[i]){
                if(!run.empty() && h[i]-run.back()>gap){
                    if(static_cast<int>(run.size())>=target && reaches(run,first,last,target))return true;
                    run.clear();
                }
                run.push_back(h[i]);
            }
            return static_cast<int>(run.size())>=target && reaches(run,first,last,target);
        }
        std::sort(groups.begin(),groups.end(),[](const Group& a,const Group& b){
            return a.options.size()<b.options.size() || (a.options.size()==b.options.size() && a.j<b.j);
        });
        // Every admissible subset deletes an entire residue class for each
        // covered prime. Reserve disjoint pools of sites for successive primes
        // and add conservative lower bounds on the required deletions.
        if(n-target<220 && groups.size()>1){
            std::vector<char> reserved(n,false);int needed=0;
            for(const auto& group:groups){
                int p=primes[group.j];std::vector<int> avail(p,0),want(p,0),labels(n);
                for(int i=0;i<n;++i)if(!reserved[i]){labels[i]=h[i]%p;++avail[labels[i]];}
                int minimum=n;
                for(const auto& z:group.options)minimum=std::min(minimum,avail[z.residue]);
                if(!minimum)continue;
                needed+=minimum;if(needed>n-target)return false;
                for(const auto& z:group.options)want[z.residue]=minimum;
                for(int i=0;i<n;++i)if(!reserved[i] && want[labels[i]]>0){--want[labels[i]];reserved[i]=true;}
            }
        }
        auto& group=groups.front();
        std::sort(group.options.begin(),group.options.end(),[](const Interval& a,const Interval& b){return a.count>b.count;});
        for(const auto& z:group.options)if(reaches(materialize(h,primes[group.j],z),first+(group.j==first),last,target))return true;
        return false;
    }
};

int main(int argc,char** argv) {
    if(argc!=6 && argc!=7){
        std::cerr << "Usage:\n  cluster_bounds beam GAP WIDTH SEED OUT [HOST]\n"
                  << "  cluster_bounds upper GAP PRIME_LIMIT SEED OUT\n"
                  << "  cluster_bounds exclude GAP PRIME_LIMIT CARDINALITY OUT_IF_FOUND\n";
        return 2;
    }
    auto t=std::chrono::steady_clock::now();
    std::string mode=argv[1];int gap=std::stoi(argv[2]), limit=std::stoi(argv[3]);unsigned seed=std::stoul(argv[4]);
    Search s(gap,seed);
    if(mode=="beam") {
        if(limit<1)throw std::invalid_argument("positive beam width required");
        if(argc==7){
            std::ifstream input(argv[6]);Pattern host;int x;
            while(input>>x)host.push_back(x);
            if(host.empty() || !std::is_sorted(host.begin(),host.end()) || host.front()<0)
                throw std::invalid_argument("invalid host");
            for(size_t i=1;i<host.size();++i)
                if(host[i]<=host[i-1] || host[i]-host[i-1]>gap)throw std::invalid_argument("host gap");
            for(int j=0;j<s.next_prime_index;++j){
                int p=s.primes[j];std::vector<bool> hit(p);
                for(int h:host)hit[h%p]=true;
                if(std::count(hit.begin(),hit.end(),true)==p)throw std::invalid_argument("host wheel");
            }
            s.roots={std::move(host)};
        }
        s.best=s.beam(limit,1000000);
    }else if(mode=="upper"){
        if(argc==7 || limit<s.primes[s.next_prime_index-1])throw std::invalid_argument("use full initial wheel");
        s.best=s.beam(3,limit);
        std::sort(s.roots.begin(),s.roots.end(),[](const Pattern& a,const Pattern& b){return a.size()>b.size();});
        for(const auto& v:s.roots)s.exhaust(v,s.next_prime_index,limit);
    }else if(mode=="exclude"){
        if(argc==7 || limit<s.primes[s.next_prime_index-1] || seed<2)throw std::invalid_argument("invalid exclusion");
        bool found=false;
        for(const auto& root:s.roots)if(s.reaches(root,s.next_prime_index,limit,static_cast<int>(seed))){found=true;break;}
        std::cout<<(found?"POSSIBLE":"EXCLUDED")<<" gap="<<gap<<" cutoff="<<limit<<" threshold="<<seed
                 <<" visits="<<s.visits<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<"\n";
        if(!found)return 0;
    }else throw std::invalid_argument("invalid search mode");
    if(s.best.empty())throw std::runtime_error("empty answer");
    std::ofstream data(argv[5]);
    for(int x:s.best)data<<x<<'\n';
    if(!data)throw std::runtime_error("unable to write result");
    std::cout<<"mode="<<mode<<" gap="<<gap<<" parameter="<<limit<<" seed="<<seed
             <<" wheel="<<s.wheel<<" size="<<s.best.size()<<" span="<<s.best.back()
             <<" visits="<<s.visits<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<"\n";
}
