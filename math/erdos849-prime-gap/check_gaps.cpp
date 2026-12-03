#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <thread>
#include <vector>

using I = std::int64_t;
constexpr I lo = 2010760, hi = 7713133853, constant = 16597;
struct Result {
    I first = 0, last = 0, count = 0, margin = INT64_MAX;
    I worst = 0, next = 0, ratio_x = 0, ratio_gap = 0, max_gap = 0, gap_start = 0;
    void observe(I x, I q) {
        if (x < lo || x > hi) return;
        const I gap = q - x, m = x - constant * gap;
        if (m < margin) { margin = m; worst = x; next = q; }
        if (!ratio_x || x * ratio_gap < ratio_x * gap) { ratio_x = x; ratio_gap = gap; }
        if (gap > max_gap) { max_gap = gap; gap_start = x; }
    }
    void join(const Result& b) {
        if (b.first == 0) return;
        if (!first) { first = b.first; observe(lo, b.first); } else { observe(last, b.first); }
        if (b.worst) observe(b.worst,b.next);
        if (b.ratio_x) observe(b.ratio_x,b.ratio_x+b.ratio_gap);
        if (b.max_gap) observe(b.gap_start,b.gap_start+b.max_gap);
        count += b.count; last = b.last;
    }
};
int main(int argc, char** argv) {
    const I upper = hi + 10000, span = 2LL*1024*1024;
    std::vector<int> primes;
    for (int p=3; I(p)*p<=upper; p+=2) {
        bool yes=true;
        for (int d : primes) { if(I(d)*d>p) break; if(p%d==0){ yes=false; break; } }
        if(yes) primes.push_back(p);
    }
    const I first_odd = lo+1, blocks=(upper-first_odd+span)/span;
    std::vector<Result> rs(blocks);
    std::atomic<int> work{0}; std::vector<std::thread> pool;
    int threads=argc>1 ? std::atoi(argv[1]) : 4;
    if(threads<1 || threads>12) return 2;
    for(int t=0;t<threads;++t) pool.emplace_back([&] {
        std::vector<unsigned char> sieve;
        for(int b;(b=work.fetch_add(1))<blocks;) {
            I start=first_odd+b*span, end=std::min(upper,start+span-1);
            sieve.assign((end-start)/2+1,1);
            for(I p:primes) {
                if(p*p>end) break;
                I begin=std::max(p*p, ((start+p-1)/p)*p);
                if(begin%2==0) begin+=p;
                for(I j=(begin-start)/2;j<I(sieve.size());j+=p) sieve[j]=0;
            }
            Result out;
            for(I j=0;j<I(sieve.size());++j) if(sieve[j]) {
                I q=start+2*j;
                if(!out.first) out.first=q;
                if(out.last) out.observe(out.last,q);
                out.last=q; if(q<=hi) ++out.count;
            }
            rs[b]=out;
        }
    });
    for(auto& t:pool)t.join();
    Result all;
    for(auto& b:rs)all.join(b);
    if(all.last<=hi || all.margin==INT64_MAX) throw std::runtime_error("missing terminal prime");
    std::cout<<"{\"left\":"<<lo<<",\"right\":"<<hi<<",\"prime_count\":"<<all.count
             <<",\"least_margin\":"<<all.margin<<",\"worst_x\":"<<all.worst<<",\"next_prime\":"<<all.next
             <<",\"ratio_x\":"<<all.ratio_x<<",\"ratio_gap\":"<<all.ratio_gap
             <<",\"optimum_integer_constant\":"<<(all.ratio_x-1)/all.ratio_gap
             <<",\"largest_gap\":"<<all.max_gap<<",\"largest_gap_start\":"<<all.gap_start<<"}\n";
    return all.margin>0 ? 0 : 1;
}
