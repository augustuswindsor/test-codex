// Exact finite verification for OEIS A208243 with the smallest practical twin q.
// Build with a C++20 compiler and optimization; run: cover N Q_LIMIT histogram.tsv [FIRST_N]
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using u64 = std::uint64_t;

// After the first divisors cover [0,s], appending d covers [0,s+d] exactly
// when d <= s+1. Otherwise s+1 is unattainable even after adding larger divisors.
std::vector<int> practical_twins(int cap) {
    std::vector<u64> sum(cap+3);
    std::vector<bool> complete(cap+3, true);
    for (int d = 1; d <= cap+2; ++d) {
        for (int m = d; m <= cap+2; m += d) {
            if (complete[m] && static_cast<u64>(d) > sum[m]+1) complete[m] = false;
            sum[m] += d;
        }
    }
    std::vector<int> twins;
    for (int q = 1; q <= cap; ++q) if (complete[q] && complete[q+2]) {
        if (q % 2) throw std::logic_error("unexpected odd practical twin");
        twins.push_back(q);
    }
    return twins;
}

// Bit i tests the odd number 2*i-1. Mark odd multiples of p starting at p*p;
// their indices form the arithmetic progression (p*p+1)/2 modulo p.
std::vector<u64> odd_prime_bits(u64 last, u64 origin_word) {
    const u64 greatest = 2*last-1;
    std::vector<unsigned> primes;
    for (unsigned p = 3; static_cast<u64>(p)*p <= greatest; p += 2) {
        bool prime = true;
        for (unsigned d : primes) {
            if (static_cast<u64>(d)*d > p) break;
            if (p % d == 0) { prime = false; break; }
        }
        if (prime) primes.push_back(p);
    }
    const u64 origin = origin_word*64;
    std::vector<u64> bits(last/64-origin_word+1, ~u64{0});
    if (!origin) bits.front() &= ~u64{3}; // i=0 and i=1 are not primes.
    unsigned used = static_cast<unsigned>(last%64+1);
    if (used != 64) bits.back() &= (u64{1} << used)-1;
    constexpr u64 block = 1u << 20;
    for (u64 lo = origin; lo <= last; lo += block) {
        const u64 end = std::min(last+1, lo+block);
        for (unsigned p : primes) {
            u64 i = (static_cast<u64>(p)*p+1)/2;
            if (i >= end) break;
            if (i < lo) i += ((lo-i+p-1)/p)*p;
            for (; i < end; i += p) bits[i/64-origin_word] &= ~(u64{1} << (i%64));
        }
    }
    return bits;
}

// The jth bit requests primality at the index 64*w+j-q/2. Negative indices
// have value zero. Thus every set bit supplies exactly the prime 2*n-1-q.
u64 shifted_word(const std::vector<u64>& primes, std::size_t w, unsigned whole, unsigned rest) {
    if (w < whole) return 0;
    const std::size_t source = w-whole;
    u64 value = primes[source] << rest;
    if (rest && source) value |= primes[source-1] >> (64-rest);
    return value;
}

struct Record {
    int q;
    u64 count = 0, first = 0, last = 0;
    std::array<u64, 12> sample{};
    unsigned samples = 0;
};

struct Word {
    std::size_t index;
    u64 remaining;
};

void account(Record& record, std::size_t w, u64 hits) {
    if (!hits) return;
    u64 base = static_cast<u64>(w)*64;
    if (!record.count) record.first = base+std::countr_zero(hits);
    record.count += std::popcount(hits);
    record.last = base+63-std::countl_zero(hits);
    while (hits && record.samples < record.sample.size()) {
        record.sample[record.samples++] = base+std::countr_zero(hits);
        hits &= hits-1;
    }
}

int main(int argc, char** argv) {
    if (argc != 4 && argc != 5) { std::cerr << "Usage: cover N Q_LIMIT histogram.tsv [FIRST_N]\n"; return 2; }
    const u64 last = std::stoull(argv[1]);
    const int cap = std::stoi(argv[2]);
    const u64 first = argc == 5 ? std::stoull(argv[4]) : 3;
    if (first < 3 || first > last || last > 1000000000000ULL || cap < 2 || cap > 1000000)
        throw std::invalid_argument("N, first or cap out of range");
    const auto began = std::chrono::steady_clock::now();
    // Include the q/2 positions preceding the interval so a witness may
    // freely cross a chunk boundary. Packed words start at a multiple of 64.
    const u64 backwards = static_cast<u64>(cap)/2;
    const u64 origin_word = first > backwards ? (first-backwards)/64 : 0;
    auto primes = odd_prime_bits(last, origin_word);
    u64 prime_count = origin_word ? 0 : 1; // Include the even prime 2 exactly in a prefix.
    for (u64 word : primes) prime_count += std::popcount(word);
    std::vector<Record> records;
    for (int q : practical_twins(cap)) records.push_back({q});
    constexpr std::size_t words_per_block = 4096;
    const std::size_t nwords = primes.size();
    u64 missing = 0, first_missing = 0, last_missing = 0;
    std::vector<Word> active;
    active.reserve(words_per_block);
    const std::size_t first_word = first/64-origin_word;
    for (std::size_t begin = first_word; begin < nwords; begin += words_per_block) {
        const std::size_t end = std::min(nwords, begin+words_per_block);
        active.clear();
        for (std::size_t w = begin; w < end; ++w) {
            u64 mask = ~u64{0};
            if (w == first_word) mask &= ~u64{0} << (first%64);
            if (w+1 == nwords && last%64 != 63) mask &= (u64{1} << (last%64+1))-1;
            active.push_back({w, mask});
        }
        for (Record& row : records) {
            if (active.empty()) break;
            const unsigned shift = row.q/2, whole = shift/64, rest = shift%64;
            std::size_t left = 0;
            for (Word word : active) {
                u64 hits = word.remaining & shifted_word(primes, word.index, whole, rest);
                account(row, word.index+origin_word, hits);
                word.remaining ^= hits;
                if (word.remaining) active[left++] = word;
            }
            active.resize(left);
        }
        for (Word word : active) {
            if (!missing) first_missing = (word.index+origin_word)*64 + std::countr_zero(word.remaining);
            missing += std::popcount(word.remaining);
            last_missing = (word.index+origin_word)*64+63-std::countl_zero(word.remaining);
        }
    }
    std::ofstream histogram(argv[3], std::ios::binary);
    histogram << "q\tcount\tfirst_n\tlast_n\n";
    u64 total = 0;
    const Record* extreme = nullptr;
    for (const auto& r : records) if (r.count) {
        histogram << r.q << '\t' << r.count << '\t' << r.first << '\t' << r.last << '\n';
        total += r.count;
        extreme = &r;
    }
    if (!histogram || total+missing != last-first+1 || !extreme) throw std::logic_error("incomplete partition or bad output");
    std::cout << "first_n=" << first << " last_n=" << last << " cap=" << cap
              << " admissible_q_tested_up_to_cap=" << records.size()
              << " prime_window_origin_index=" << 64*origin_word << " prime_count_in_window=" << prime_count << " represented=" << total
              << " unrepresented=" << missing << " first_unrepresented=" << first_missing
              << " last_unrepresented=" << last_missing << "\nmax_min_q=" << extreme->q
              << " occurrences=" << extreme->count << " first=" << extreme->first << " last=" << extreme->last
              << " sample=";
    for (unsigned i = 0; i < extreme->samples; ++i) std::cout << (i ? "," : "") << extreme->sample[i];
    std::cout << "\nseconds=" << std::chrono::duration<double>(std::chrono::steady_clock::now()-began).count() << '\n';
    return missing ? 1 : 0;
}
