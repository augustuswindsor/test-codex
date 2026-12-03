// A band-shuffled residue beam with explicit next-prime forecasts.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

constexpr int gap = 24;
using Pattern = std::vector<int>;

struct Piece {
    int parent, first, past, residue, size;
    uint64_t tie;
};

struct Forecast {
    Pattern sites;
    int forecast;
};

int rem(int x, int p) {
    int r = x % p;
    return r < 0 ? r+p : r;
}

Pattern primes(int stop) {
    Pattern out;
    for (int p = 2; p <= stop; ++p) {
        bool prime = true;
        for (int q : out) {
            if (q*q > p) break;
            if (!(p % q)) { prime = false; break; }
        }
        if (prime) out.push_back(p);
    }
    return out;
}

template<class Output>
void parts(const Pattern& sites, int p, int id, Output emit) {
    const int n = static_cast<int>(sites.size());
    if (p > n) { emit(Piece{id, 0, n, -1, n, 0}); return; }
    Pattern count(p), first(p), dropped(p);
    for (int x : sites) ++count[rem(x, p)];
    if (std::find(count.begin(), count.end(), 0) != count.end()) {
        emit(Piece{id, 0, n, -1, n, 0});
        return;
    }
    // All searched primes are larger than the gap, so two adjacent
    // sites of the same class cannot occur in the connected input.
    for (int i = 0; i < n; ++i) {
        const int r = rem(sites[i], p);
        if (i > 0 && i+1 < n && sites[i+1] - sites[i-1] > gap) {
            const int size = i - first[r] - dropped[r];
            if (size) emit(Piece{id, first[r], i, r, size, 0});
            first[r] = i+1;
            dropped[r] = 0;
        } else {
            ++dropped[r];
        }
    }
    for (int r = 0; r < p; ++r) {
        const int size = n - first[r] - dropped[r];
        if (size) emit(Piece{id, first[r], n, r, size, 0});
    }
}

Pattern materialize(const Pattern& sites, const Piece& part, int p) {
    Pattern out;
    out.reserve(part.size);
    for (int i = part.first; i < part.past; ++i)
        if (part.residue < 0 || rem(sites[i], p) != part.residue) out.push_back(sites[i]);
    return out;
}

uint64_t hash(const Pattern& sites) {
    uint64_t value = 1469598103934665603ULL;
    for (int x : sites) {
        value ^= static_cast<uint64_t>(x - sites.front());
        value *= 1099511628211ULL;
    }
    return value;
}

int bestCap(const Pattern& sites, int p) {
    int cap = 0;
    parts(sites, p, 0, [&](const Piece& part){ cap = std::max(cap, part.size); });
    return cap;
}

void run(Pattern root, int frozen, int width, uint64_t seed, const std::string& output) {
    std::mt19937_64 rng(seed);
    auto schedule = primes(3150);
    schedule.erase(schedule.begin(), std::upper_bound(schedule.begin(), schedule.end(), frozen));
    for (size_t first = 0; first < schedule.size() && schedule[first] < 500;) {
        const size_t band = schedule[first] < 180 ? 4 : 8;
        const auto last = std::min(schedule.size(), first + band);
        std::shuffle(schedule.begin()+first, schedule.begin()+last, rng);
        first = last;
    }
    std::vector<Pattern> frontier;
    frontier.push_back(std::move(root));
    for (size_t depth = 0; depth < schedule.size(); ++depth) {
        const int p = schedule[depth];
        const int cutoff = 2550;
        std::vector<Piece> pool;
        for (size_t i = 0; i < frontier.size(); ++i) {
            parts(frontier[i], p, static_cast<int>(i), [&](Piece piece) {
                if (piece.size >= cutoff) {
                    piece.tie = rng();
                    pool.push_back(piece);
                }
            });
        }
        if (pool.empty()) { std::cout << "empty at prime " << p << std::endl; return; }
        auto rawOrder = [](const Piece& a, const Piece& b) {
            return a.size != b.size ? a.size > b.size : a.tie < b.tie;
        };
        const size_t raw = std::min(pool.size(), static_cast<size_t>(4*width));
        if (raw < pool.size()) {
            std::nth_element(pool.begin(), pool.begin()+raw, pool.end(), rawOrder);
            pool.resize(raw);
        }
        std::sort(pool.begin(), pool.end(), rawOrder);
        std::vector<Forecast> candidates;
        std::unordered_set<uint64_t> unique;
        for (const Piece& piece : pool) {
            auto sites = materialize(frontier[piece.parent], piece, p);
            if (!unique.insert(hash(sites)).second) continue;
            const int capA = depth+1 < schedule.size() ? bestCap(sites, schedule[depth+1]) : piece.size;
            const int capB = depth+2 < schedule.size() ? bestCap(sites, schedule[depth+2]) : piece.size;
            candidates.push_back({std::move(sites), 2*piece.size + 2*std::min(capA, capB) + capA + capB});
        }
        auto foreOrder = [](const Forecast& a, const Forecast& b) {
            if (a.forecast != b.forecast) return a.forecast > b.forecast;
            if (a.sites.size() != b.sites.size()) return a.sites.size() > b.sites.size();
            return a.sites < b.sites;
        };
        std::sort(candidates.begin(), candidates.end(), foreOrder);
        frontier.clear();
        // Retain the best forecasts, reserving some positions for distinct
        // endpoint pairs among otherwise comparably promising continuations.
        std::unordered_set<uint64_t> endpoints;
        const size_t elite = std::min(candidates.size(), static_cast<size_t>(3*width/4));
        for (size_t i = 0; i < elite; ++i) {
            auto& sites = candidates[i].sites;
            const uint64_t key = (uint64_t{static_cast<uint32_t>(sites.front())} << 32) |
                                  static_cast<uint32_t>(sites.back());
            endpoints.insert(key);
            frontier.push_back(std::move(sites));
        }
        for (size_t i = elite; i < candidates.size() && frontier.size() < static_cast<size_t>(width); ++i) {
            auto& sites = candidates[i].sites;
            const uint64_t key = (uint64_t{static_cast<uint32_t>(sites.front())} << 32) |
                                  static_cast<uint32_t>(sites.back());
            if (endpoints.insert(key).second) frontier.push_back(std::move(sites));
        }
        for (size_t i = elite; i < candidates.size() && frontier.size() < static_cast<size_t>(width); ++i)
            if (!candidates[i].sites.empty()) frontier.push_back(std::move(candidates[i].sites));
        if (depth % 8 == 0 || p > 750)
            std::cout << "depth=" << depth << " p=" << p << " beam=" << frontier.size()
                      << " first=" << frontier[0].size() << " size-top=" << pool[0].size << std::endl;
        if (p > 800) {
            const auto& best = *std::max_element(frontier.begin(), frontier.end(),
                [](const Pattern& a, const Pattern& b){ return a.size() < b.size(); });
            bool allPass = true;
            for (int q : schedule) {
                if (q > static_cast<int>(best.size())) continue;
                if (bestCap(best, q) < static_cast<int>(best.size())) { allPass = false; break; }
            }
            if (allPass) {
                std::ofstream f(output);
                for (int x : best) f << x - best.front() << '\n';
                if (!f) throw std::runtime_error("cannot save witness");
                std::cout << "record=" << best.size() << " span=" << best.back() - best.front() << std::endl;
                return;
            }
        }
    }
}

int main(int argc, char** argv) {
    if (argc != 6) throw std::invalid_argument("usage: lookahead HOST FILEOUT FROZEN WIDTH SEED");
    std::ifstream in(argv[1]);
    Pattern row;
    int x;
    while (in >> x) row.push_back(x);
    const int frozen = std::stoi(argv[3]), width = std::stoi(argv[4]);
    if (frozen <= gap || width < 4 || row.empty()) throw std::invalid_argument("invalid host or beam");
    run(std::move(row), frozen, width, std::stoull(argv[5]), argv[2]);
}
