#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

// The recorded bank has 3259 points in one class modulo 6. At primes
// greater than 300000 each of the two forbidden residues hits at most once.
constexpr int original_limit = 1750000;
constexpr int large_limit = 300000;
constexpr int small_limit = 197;
constexpr int sparse_threshold = 4;
using Index = std::uint16_t;

std::vector<int> primes_to(int limit) {
    std::vector<bool> prime(limit + 1, true);
    std::vector<int> result;
    for (int p = 2; p <= limit; ++p) {
        if (!prime[p]) continue;
        result.push_back(p);
        if (p <= limit / p)
            for (int n = p*p; n <= limit; n += p) prime[n] = false;
    }
    return result;
}

int trial_order(int n, const std::vector<int>& primes) {
    int count = 0;
    for (int p : primes) {
        if (p > n / p) break;
        while (n % p == 0) { n /= p; ++count; }
    }
    return count + (n > 1);
}

std::vector<int> bank(int endpoint_limit, const std::vector<int>& primes) {
    // Add one to Omega at multiples of every prime power. Thus squares count twice.
    std::vector<std::uint8_t> omega(endpoint_limit + 9);
    for (int p : primes_to(endpoint_limit + 8)) {
        for (int power = p; ; power *= p) {
            for (int n = power; n <= endpoint_limit + 8; n += power) ++omega[n];
            if (power > (endpoint_limit + 8) / p) break;
        }
    }
    std::vector<int> points;
    for (int q = 5; q <= endpoint_limit; q += 6) {
        if (omega[q] != 1 || omega[q+6] != 1 || omega[q+2] > 2 || omega[q+8] > 2) continue;
        for (int x : {q, q+2, q+6, q+8})
            if (omega[x] != trial_order(x, primes)) throw std::runtime_error("trial division mismatch");
        points.push_back(q);
    }
    if (points.empty() || points.size() >= 65536 || (endpoint_limit == original_limit &&
        (points.size() != 3259 || points.back() != 1749611))) throw std::runtime_error("wrong bank");
    return points;
}

struct Small {
    int prime;
    std::vector<std::uint8_t> residue;

    int capacity(const std::vector<Index>& subset) const {
        std::array<Index, small_limit+2> counts{};
        for (Index i : subset) ++counts[residue[i]];
        counts[prime] = counts[0]; counts[prime+1] = counts[1];
        int maximum = 0;
        for (int t = 0; t < prime; ++t) maximum = std::max(maximum, counts[t]+counts[t+2]);
        return maximum;
    }

    std::vector<Index> remove(const std::vector<Index>& subset, int r) const {
        std::vector<Index> kept;
        kept.reserve(subset.size());
        int s = (r+2) % prime;
        for (Index i : subset)
            if (residue[i] != r && residue[i] != s) kept.push_back(i);
        return kept;
    }
};

struct HitGroup { int start, size; };
struct Large { std::vector<HitGroup> groups; };
struct Factors { int first=0, second=0; };

struct Proof {
    int k, wanted, max_depth, max_nodes;
    int weakest = 1000000;
    std::uint64_t leaves = 0, refinements = 0, prefixes = 0;
    std::vector<std::pair<int,int>> path;
    std::vector<Small> small;
    std::vector<Large> large;
    std::vector<Index> group_members;
    std::vector<int> high;
    std::vector<int> coordinates;
    std::vector<Factors> factors;
    std::vector<int> pair_count, frequency;
    int high_floor = sparse_threshold;

    Proof(int slots, int target, int depth, int nodes) :
        k(slots), wanted(target), max_depth(depth), max_nodes(nodes) {}

    void build(const std::vector<int>& points, const std::vector<int>& primes) {
        for (int q : points) coordinates.push_back((q-5)/6);
        const int width = coordinates.back()-coordinates.front();
        high_floor = std::max(sparse_threshold, 2*(1+width/(large_limit+1)));
        factors.resize(width+1);
        pair_count.assign(width+1,0);
        frequency.assign(width+1,0);
        for (int p : primes_to(width)) if (p > small_limit) {
            for (int d = p; d <= width; d += p) {
                auto& f = factors[d];
                if (!f.first) f.first = p;
                else if (!f.second) f.second = p;
                else throw std::runtime_error("three high factors in a difference");
            }
        }
        std::vector<int> counts(large_limit), starts(large_limit), write(large_limit), used, left(points.size());
        for (int p : primes) {
            if (p < 5) continue;
            if (p <= small_limit) {
                Small row{p, {}};
                for (int q : points) row.residue.push_back(static_cast<std::uint8_t>(q%p));
                small.push_back(std::move(row));
                continue;
            }
            used.clear();
            for (std::size_t i = 0; i < points.size(); ++i) {
                int a = points[i] % p, b = a >= 2 ? a-2 : a+p-2;
                left[i] = a;
                if (counts[a]++ == 0) used.push_back(a);
                if (counts[b]++ == 0) used.push_back(b);
            }
            Large row;
            for (int r : used) if (counts[r] > sparse_threshold) {
                starts[r] = static_cast<int>(group_members.size());
                write[r] = starts[r];
                group_members.resize(group_members.size()+counts[r]);
                row.groups.push_back({starts[r], counts[r]});
            }
            if (!row.groups.empty()) {
                for (Index i = 0; i < points.size(); ++i) {
                    int a = left[i], b = a >= 2 ? a-2 : a+p-2;
                    if (counts[a] > sparse_threshold) group_members[write[a]++] = i;
                    if (counts[b] > sparse_threshold) group_members[write[b]++] = i;
                }
                std::sort(row.groups.begin(), row.groups.end(), [](auto a, auto b) {return a.size > b.size;});
                large.push_back(std::move(row));
            }
            for (int r : used) counts[r] = 0;
        }
    }

    void condition_high(const std::vector<Index>& subset, std::size_t bank_size) {
        std::vector<std::uint8_t> alive(bank_size);
        for (Index i : subset) alive[i] = 1;
        high.assign(k, high_floor);
        for (const auto& row : large) {
            int maximum = high_floor;
            for (auto group : row.groups) {
                if (group.size <= maximum) break;
                int count = 0;
                for (int j = 0; j < group.size; ++j) count += alive[group_members[group.start+j]];
                maximum = std::max(maximum, count);
            }
            if (maximum > high_floor) high.push_back(maximum);
        }
        std::partial_sort(high.begin(), high.begin()+k, high.end(), std::greater<int>());
        high.resize(k);
    }

    // For a small remaining set, at least four hits in two residues imply
    // at least two pairs lying in equal residues of the chosen prime.
    std::vector<int> high_on_short_subset(const std::vector<Index>& subset) {
        std::vector<int> touched, candidates;
        for (std::size_t i = 0; i < subset.size(); ++i) {
            for (std::size_t j = 0; j < i; ++j) {
                auto f = factors[coordinates[subset[i]]-coordinates[subset[j]]];
                for (int p : {f.first, f.second}) if (p) {
                    int count = ++pair_count[p];
                    if (count == 1) touched.push_back(p);
                    if (count == 2) candidates.push_back(p);
                }
            }
        }
        for (int p : touched) pair_count[p] = 0;
        std::vector<int> result(k,3), residues(subset.size());
        for (int p : candidates) {
            for (std::size_t i = 0; i < subset.size(); ++i) {
                residues[i]=(6*coordinates[subset[i]]+5)%p;
                ++frequency[residues[i]];
            }
            int maximum = 0;
            for (int a : residues) {
                int up = a+2 < p ? a+2 : a+2-p;
                int down = a>=2 ? a-2 : a+p-2;
                maximum = std::max(maximum, frequency[a]+std::max(frequency[up],frequency[down]));
            }
            if (maximum>3) result.push_back(maximum);
            for (int a : residues) frequency[a]=0;
        }
        std::partial_sort(result.begin(),result.begin()+k,result.end(),std::greater<int>());
        result.resize(k);
        return result;
    }

    bool solve(const std::vector<Index>& subset, int budget, std::uint64_t available, int depth,
               const std::vector<int>& inherited) {
        std::vector<int> small_costs;
        int best = -1, best_loss = -1;
        for (std::size_t i = 3; i < small.size(); ++i) if ((available >> i) & 1) {
            int lost = small[i].capacity(subset);
            small_costs.push_back(lost);
            if (lost > best_loss) { best_loss = lost; best = static_cast<int>(i); }
        }
        auto costs = small_costs;
        costs.insert(costs.end(),inherited.begin(),inherited.end());
        std::partial_sort(costs.begin(),costs.begin()+budget,costs.end(),std::greater<int>());
        int bound = static_cast<int>(subset.size()) - std::accumulate(costs.begin(),costs.begin()+budget,0);
        const std::vector<int>* effective = &inherited;
        std::vector<int> fresh;
        if (bound < wanted && budget && subset.size() <= 170 && inherited.front()>3 &&
            inherited.front() >= costs[budget-1]) {
            fresh = high_on_short_subset(subset);
            for (int j=0; j<k; ++j) fresh[j]=std::min(fresh[j],inherited[j]);
            effective = &fresh;
            costs = small_costs;
            costs.insert(costs.end(),fresh.begin(),fresh.end());
            std::partial_sort(costs.begin(),costs.begin()+budget,costs.end(),std::greater<int>());
            bound = static_cast<int>(subset.size()) - std::accumulate(costs.begin(),costs.begin()+budget,0);
        }
        if (bound >= wanted) {
            ++leaves;
            weakest = std::min(weakest, bound);
            return true;
        }
        if (budget == 0 || depth == max_depth || best < 0 || refinements >= static_cast<unsigned>(max_nodes)) {
            std::cout << "unresolved simple=" << bound << " kept=" << subset.size() << " remaining=" << budget << " path=";
            for (auto [p,r] : path) std::cout << p << ":" << r << " ";
            std::cout << "\n";
            return false;
        }
        ++refinements;
        const auto& row = small[best];
        available ^= std::uint64_t(1) << best;
        path.emplace_back(row.prime,-1);
        bool passed = solve(subset, budget, available, depth+1,*effective);
        for (int r = 0; r < row.prime && passed; ++r) {
            path.back().second = r;
            passed = solve(row.remove(subset,r), budget-1, available, depth+1,*effective);
        }
        path.pop_back();
        return passed;
    }

    bool prefix(const std::vector<Index>& subset, int budget, int depth, std::size_t bank_size) {
        if (depth == 3) {
            ++prefixes;
            condition_high(subset,bank_size);
            return solve(subset,budget,(std::uint64_t(1)<<small.size())-1,0,high);
        }
        const auto& row = small[depth];
        path.emplace_back(row.prime,-1);
        bool passed = prefix(subset,budget,depth+1,bank_size);
        for (int r = 0; r < row.prime && passed; ++r) {
            path.back().second = r;
            passed = prefix(row.remove(subset,r),budget-1,depth+1,bank_size);
        }
        path.pop_back();
        return passed;
    }
};

int main(int argc, char** argv) {
    if (argc != 5 && argc != 6) {
        std::cerr << "Usage: SmallRightModuli slots reserve max_extra_depth max_nodes [right_limit]\n";
        return 2;
    }
    Proof proof(std::stoi(argv[1]),std::stoi(argv[2]),std::stoi(argv[3]),std::stoi(argv[4]));
    if (proof.k < 3 || proof.k > 40 || proof.wanted <= 0 || proof.max_depth < 0 || proof.max_nodes <= 0) return 2;
    int right_limit = argc == 6 ? std::stoi(argv[5]) : original_limit;
    if (right_limit < 100000 || right_limit > 6000000) return 2;
    auto primes = primes_to(large_limit);
    auto points = bank(right_limit,primes);
    proof.build(points,primes);
    if (proof.small.size() >= 64 || proof.small[0].prime != 5 ||
        proof.small[1].prime != 7 || proof.small[2].prime != 11) throw std::runtime_error("bad small primes");
    std::vector<Index> full(points.size());
    std::iota(full.begin(),full.end(),0);
    bool ok = proof.prefix(full,proof.k,0,points.size());
    std::cout << "bank=" << points.size() << " max=" << points.back() << " k=" << proof.k << " reserve=" << proof.wanted
              << " high_floor=" << proof.high_floor
              << " prefixes=" << proof.prefixes << " refinements=" << proof.refinements << " leaves=" << proof.leaves
              << " min_certified_leaf=" << proof.weakest << " proof=" << ok << "\n";
    if (ok && proof.prefixes != 576) throw std::runtime_error("prefix count");
    return ok ? 0 : 1;
}
