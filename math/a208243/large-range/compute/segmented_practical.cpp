#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

#ifdef _MSC_VER
#include <intrin.h>
#endif

using Clock = std::chrono::steady_clock;

static unsigned population(std::uint64_t bits) {
#ifdef _MSC_VER
    return static_cast<unsigned>(__popcnt64(bits));
#else
    return static_cast<unsigned>(__builtin_popcountll(bits));
#endif
}

static unsigned trailing_zeroes(std::uint64_t bits) {
#ifdef _MSC_VER
    unsigned long index = 0;
    _BitScanForward64(&index, bits);
    return static_cast<unsigned>(index);
#else
    return static_cast<unsigned>(__builtin_ctzll(bits));
#endif
}

struct Candidate {
    std::uint32_t q;
    std::size_t word_offset = 0;
    unsigned bit_offset = 0;
    std::uint64_t count = 0;
};

static std::vector<Candidate> read_candidates(const std::string& filename) {
    std::ifstream input(filename);
    std::vector<Candidate> candidates;
    std::uint64_t q = 0;
    while (input >> q) {
        if (q == 0 || q % 2 != 0 || q > std::numeric_limits<std::uint32_t>::max() ||
            (!candidates.empty() && q <= candidates.back().q)) {
            throw std::runtime_error("Expected strictly increasing positive even candidates");
        }
        candidates.push_back({static_cast<std::uint32_t>(q)});
    }
    if (!input.eof() || candidates.empty()) {
        throw std::runtime_error("Could not read the practical-pair candidate list");
    }
    return candidates;
}

static std::vector<std::uint32_t> base_primes(std::uint64_t max_prime) {
    auto root = static_cast<std::uint64_t>(std::sqrt(static_cast<long double>(max_prime)));
    while (root + 1 <= max_prime / (root + 1)) ++root;
    while (root > max_prime / root) --root;
    std::vector<bool> composite(root + 1);
    std::vector<std::uint32_t> primes;
    for (std::uint64_t p = 3; p <= root; p += 2) {
        if (composite[p]) continue;
        primes.push_back(static_cast<std::uint32_t>(p));
        for (std::uint64_t m = p * p; m <= root; m += 2 * p) composite[m] = true;
    }
    return primes;
}

// An odd number p=2*k+1 occupies index k. Indices k<=0 never represent primes.
static void sieve_segment(std::vector<std::uint64_t>& words, std::int64_t low,
                          std::int64_t high, const std::vector<std::uint32_t>& primes) {
    const auto count = static_cast<std::size_t>(high - low + 1);
    words.assign((count + 63) / 64 + 1, ~std::uint64_t(0));
    words.back() = 0;
    for (std::int64_t index = low; index <= high && index <= 0; ++index) {
        const auto bit = static_cast<std::size_t>(index - low);
        words[bit / 64] &= ~(std::uint64_t(1) << (bit % 64));
    }
    for (auto prime : primes) {
        const std::int64_t p = prime;
        std::int64_t first = (p * p - 1) / 2;
        if (first > high) break;
        if (first < low) {
            std::int64_t offset = (p - 1) / 2 - low % p;
            if (offset < 0) offset += p;
            first = low + offset;
        }
        for (std::int64_t index = first; index <= high; index += p) {
            const auto bit = static_cast<std::size_t>(index - low);
            words[bit / 64] &= ~(std::uint64_t(1) << (bit % 64));
        }
    }
}

static void append_positions(std::vector<std::uint64_t>& positions, std::uint64_t first,
                             std::uint64_t bits) {
    while (bits != 0) {
        positions.push_back(first + trailing_zeroes(bits));
        bits &= bits - 1;
    }
}

int main(int argc, char** argv) {
    if (argc != 4 && argc != 5) {
        std::cerr << "Usage: segmented_practical CANDIDATES LAST_N OUTPUT_PREFIX [FIRST_N]\n";
        return 2;
    }
    try {
        const auto started = Clock::now();
        auto candidates = read_candidates(argv[1]);
        const std::uint64_t limit = std::stoull(argv[2]);
        const std::string prefix = argv[3];
        const std::uint64_t first_n = argc == 5 ? std::stoull(argv[4]) : 3;
        if (first_n < 3 || first_n > limit ||
            limit > static_cast<std::uint64_t>(std::numeric_limits<std::int64_t>::max() / 2)) {
            throw std::runtime_error("The requested interval is outside the supported sieve range");
        }
        const std::uint64_t total_rows = limit - first_n + 1;
        const auto maximum_shift = std::int64_t(candidates.back().q / 2) + 1;
        const auto minimum_shift = std::int64_t(candidates.front().q / 2) + 1;
        for (Candidate& c : candidates) {
            const auto offset = maximum_shift - (std::int64_t(c.q / 2) + 1);
            c.word_offset = static_cast<std::size_t>(offset / 64);
            c.bit_offset = static_cast<unsigned>(offset % 64);
        }
        const auto small_primes = base_primes(2 * limit - 1);
        constexpr std::uint64_t segment_rows = std::uint64_t(1) << 21;
        const std::uint64_t progress_step = total_rows > 1000000000 ? 1000000000 : 100000000;
        std::vector<std::uint64_t> sieve;
        std::vector<std::uint64_t> maximum_positions;
        std::vector<std::uint64_t> first_uncovered;
        std::uint32_t maximum_q = 0;
        std::uint64_t uncovered = 0;
        for (std::uint64_t first = first_n; first <= limit; first += segment_rows) {
            const std::uint64_t length = std::min(segment_rows, limit - first + 1);
            const std::uint64_t last = first + length - 1;
            sieve_segment(sieve, std::int64_t(first) - maximum_shift,
                          std::int64_t(last) - minimum_shift, small_primes);
            for (std::size_t word = 0; word < (length + 63) / 64; ++word) {
                const auto remaining_rows = length - std::uint64_t(64) * word;
                std::uint64_t unknown = remaining_rows < 64
                    ? (std::uint64_t(1) << remaining_rows) - 1
                    : ~std::uint64_t(0);
                const std::uint64_t word_first = first + std::uint64_t(64) * word;
                for (Candidate& c : candidates) {
                    const auto offset = word + c.word_offset;
                    std::uint64_t possible = sieve[offset] >> c.bit_offset;
                    if (c.bit_offset != 0) possible |= sieve[offset + 1] << (64 - c.bit_offset);
                    const auto hit = unknown & possible;
                    if (hit == 0) continue;
                    c.count += population(hit);
                    if (c.q >= maximum_q) {
                        if (c.q != maximum_q) {
                            maximum_q = c.q;
                            maximum_positions.clear();
                        }
                        append_positions(maximum_positions, word_first, hit);
                    }
                    unknown ^= hit;
                    if (unknown == 0) break;
                }
                uncovered += population(unknown);
                while (unknown != 0 && first_uncovered.size() < 512) {
                    first_uncovered.push_back(word_first + trailing_zeroes(unknown));
                    unknown &= unknown - 1;
                }
            }
            if (last / progress_step > (first - 1) / progress_step || last == limit) {
                const double seconds = std::chrono::duration<double>(Clock::now() - started).count();
                std::cerr << "through n=" << last << " uncovered=" << uncovered
                          << " max_q=" << maximum_q << " elapsed_s=" << seconds << '\n';
            }
        }
        const double seconds = std::chrono::duration<double>(Clock::now() - started).count();
        std::ofstream counts(prefix + "-q-counts.tsv");
        std::ofstream maxima(prefix + "-max-positions.tsv");
        std::ofstream missing(prefix + "-first-uncovered.txt");
        std::ofstream metadata(prefix + "-summary.json");
        if (!counts || !maxima || !missing || !metadata) {
            throw std::runtime_error("Could not create output files");
        }
        std::uint64_t covered = 0;
        counts << "q\tcount\n";
        for (const auto& c : candidates) {
            counts << c.q << '\t' << c.count << '\n';
            covered += c.count;
        }
        if (covered + uncovered != total_rows) throw std::runtime_error("Counts do not partition the range");
        if (maximum_q != 0) {
            const auto found = std::find_if(candidates.begin(), candidates.end(),
                                            [maximum_q](const Candidate& c) { return c.q == maximum_q; });
            if (found->count != maximum_positions.size()) {
                throw std::runtime_error("Maximum count does not match the recorded positions");
            }
        }
        maxima << "n\tq\tp\n";
        for (auto n : maximum_positions) maxima << n << '\t' << maximum_q << '\t' << 2 * n - 1 - maximum_q << '\n';
        for (auto n : first_uncovered) missing << n << '\n';
        const auto render = [&](std::ostream& out) {
            out << "{\n  \"first_n\": " << first_n << ",\n  \"last_n\": " << limit
                << ",\n  \"tested\": " << total_rows
                << ",\n  \"covered\": " << covered
                << ",\n  \"uncovered\": " << uncovered
                << ",\n  \"candidate_count\": " << candidates.size()
                << ",\n  \"largest_candidate\": " << candidates.back().q
                << ",\n  \"maximum_minimum_q\": " << maximum_q
                << ",\n  \"maximum_count\": " << maximum_positions.size()
                << ",\n  \"segment_rows\": " << segment_rows
                << ",\n  \"elapsed_seconds\": " << std::fixed << std::setprecision(3) << seconds << "\n}\n";
        };
        render(metadata);
        render(std::cout);
        if (!counts || !maxima || !missing || !metadata) throw std::runtime_error("Could not finish writing outputs");
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
