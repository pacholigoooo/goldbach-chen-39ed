#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = std::uint64_t;
constexpr unsigned conditional_limit = 307;
constexpr unsigned k_max = 64;
constexpr unsigned step = 1050;

struct SmallPrime {
    unsigned p;
    std::vector<unsigned short> residues;
};

struct LargePrime {
    unsigned p;
    std::vector<unsigned> residues;
};

std::vector<unsigned> primes_to(unsigned limit) {
    std::vector<char> composite(limit + 1);
    std::vector<unsigned> out;
    for (unsigned i = 2; i <= limit; ++i) {
        if (composite[i]) continue;
        out.push_back(i);
        if (i <= limit / i)
            for (unsigned j = i * i; j <= limit; j += i) composite[j] = 1;
    }
    return out;
}

unsigned max_loss(const SmallPrime& row, const std::vector<unsigned short>& ids) {
    unsigned short counts[conditional_limit + 2] = {};
    for (auto i : ids) ++counts[row.residues[i]];
    counts[row.p] = counts[0]; counts[row.p + 1] = counts[1];
    unsigned maximum = 0;
    for (unsigned j = 0; j < row.p; ++j)
        maximum = std::max(maximum, unsigned(counts[j] + counts[j + 2]));
    return maximum;
}

struct Certificate {
    std::vector<SmallPrime> rows;
    std::vector<LargePrime> high_rows;
    std::vector<unsigned> global_caps;
    std::vector<unsigned> lower = std::vector<unsigned>(k_max + 1,
                                          std::numeric_limits<unsigned>::max());
    unsigned split = 4;
    unsigned prefix_depth = 0, spacing_cap = 0, max_tested = 200000;
    u64 leaves = 0;
    unsigned goal_k = 0, goal_m = 0, final_depth = 0;
    u64 additional_splits = 0, unresolved = 0;

    std::vector<unsigned> prefix_caps(const std::vector<unsigned short>& ids) const {
        std::vector<unsigned> caps(k_max, spacing_cap);
        std::vector<unsigned short> freq(max_tested + 1);
        for (const auto& row : high_rows) {
            for (auto id : ids) ++freq[row.residues[id]];
            unsigned m = 0;
            for (auto id : ids) {
                unsigned a = row.residues[id];
                unsigned b = a + 2 < row.p ? a + 2 : a + 2 - row.p;
                unsigned c = a >= 2 ? a - 2 : a + row.p - 2;
                m = std::max(m, unsigned(freq[a] + std::max(freq[b], freq[c])));
            }
            caps.push_back(m);
            for (auto id : ids) freq[row.residues[id]] = 0;
        }
        std::sort(caps.begin(), caps.end(), std::greater<unsigned>());
        caps.resize(k_max);
        return caps;
    }

    std::vector<unsigned> caps_at(const std::vector<unsigned short>& ids, unsigned depth) const {
        auto caps = global_caps;
        for (unsigned i = depth; i < rows.size(); ++i)
            caps.push_back(max_loss(rows[i], ids));
        std::sort(caps.begin(), caps.end(), std::greater<unsigned>());
        return caps;
    }

    void refine(const std::vector<unsigned short>& ids, unsigned used, unsigned depth, bool known_short = false) {
        if (used > goal_k || unresolved) return;
        if (!known_short) {
            const auto caps = caps_at(ids, depth);
            unsigned cost = std::accumulate(caps.begin(), caps.begin() + goal_k - used, 0u);
            if (cost + goal_m <= ids.size()) return;
        }
        if (depth == final_depth) { ++unresolved; return; }
        ++additional_splits;
        refine(ids, used, depth + 1);
        const auto& row = rows[depth];
        for (unsigned a = 0; a < row.p && !unresolved; ++a) {
            std::vector<unsigned short> remaining;
            unsigned b = (a + 2) % row.p;
            for (auto id : ids)
                if (row.residues[id] != a && row.residues[id] != b) remaining.push_back(id);
            refine(remaining, used + 1, depth + 1);
        }
    }

    void leaf(const std::vector<unsigned short>& ids, unsigned used) {
        ++leaves;
        const auto caps = caps_at(ids, split);
        unsigned loss = 0;
        for (unsigned k = used; k <= k_max; ++k) {
            if (k > used) loss += caps[k - used - 1];
            unsigned remain = ids.size() > loss ? static_cast<unsigned>(ids.size()) - loss : 0;
            lower[k] = std::min(lower[k], remain);
            if (k == goal_k && remain < goal_m) refine(ids, used, split, true);
        }
    }

    void visit(unsigned depth, const std::vector<unsigned short>& ids, unsigned used) {
        if (depth == split) { leaf(ids, used); return; }
        std::vector<unsigned> previous;
        bool update = prefix_depth && depth == prefix_depth;
        if (update) {
            previous = std::move(global_caps);
            global_caps = prefix_caps(ids);
        }
        visit(depth + 1, ids, used);
        const auto& row = rows[depth];
        for (unsigned a = 0; a < row.p; ++a) {
            const unsigned b = (a + 2) % row.p;
            std::vector<unsigned short> remaining;
            remaining.reserve(ids.size());
            for (auto i : ids) {
                auto q = row.residues[i];
                if (q != a && q != b) remaining.push_back(i);
            }
            visit(depth + 1, remaining, used + 1);
        }
        if (update) global_caps = std::move(previous);
    }
};

int main(int argc, char** argv) {
    if (argc < 2 || argc > 7 || argc == 5 || argc == 6) {
        std::cerr << "Usage: HardRowSparseModuli rights.txt [split_count [prefix_depth [final_depth k survivors]]]\n";
        return 2;
    }
    std::ifstream input(argv[1]);
    std::vector<u64> rights;
    u64 q;
    while (input >> q) {
        if (!rights.empty() && (q % step != rights.front() % step || q <= rights.back()))
            throw std::runtime_error("Invalid right progression");
        rights.push_back(q);
    }
    if (rights.size() < 1000 || rights.size() >= 65536 || rights.front() < 2500000648547ULL ||
        rights.back() > 2501313218897ULL) throw std::runtime_error("Invalid bank");
    unsigned right_class = static_cast<unsigned>(rights.front() % step);
    if (right_class != 347 && right_class != 353 && right_class != 647 && right_class != 653)
        throw std::runtime_error("Unexpected right class");
    Certificate cert;
    if (argc >= 3) cert.split = static_cast<unsigned>(std::stoul(argv[2]));
    if (cert.split > 5) throw std::runtime_error("At most five explicit small primes supported");
    if (argc >= 4) {
        cert.prefix_depth = static_cast<unsigned>(std::stoul(argv[3]));
        if (cert.prefix_depth != 2 || cert.split <= 2) throw std::runtime_error("Prefix mode uses two primes");
        cert.max_tested = 300000;
    }
    if (argc == 7) {
        cert.final_depth = static_cast<unsigned>(std::stoul(argv[4]));
        cert.goal_k = static_cast<unsigned>(std::stoul(argv[5]));
        cert.goal_m = static_cast<unsigned>(std::stoul(argv[6]));
        if (cert.final_depth < cert.split || cert.final_depth > 10 || cert.goal_k > k_max ||
            !cert.goal_m || !cert.goal_k) throw std::runtime_error("Invalid refinement parameters");
    }
    size_t width = static_cast<size_t>((rights.back() - rights.front()) / step);
    unsigned untested_max = 2u * (static_cast<unsigned>(width / (cert.max_tested + 1)) + 1);
    cert.spacing_cap = untested_max;
    cert.global_caps.assign(k_max, untested_max);
    std::vector<unsigned short> large_counts(cert.max_tested + 1);
    std::vector<unsigned> residues(rights.size());
    for (unsigned p : primes_to(cert.max_tested)) {
        if (p <= 7) continue;
        if (p <= conditional_limit) {
            SmallPrime row{p, {}};
            for (u64 r : rights) row.residues.push_back(static_cast<unsigned short>(r % p));
            cert.rows.push_back(std::move(row));
        } else {
            for (size_t i = 0; i < rights.size(); ++i) {
                residues[i] = static_cast<unsigned>(rights[i] % p);
                ++large_counts[residues[i]];
            }
            unsigned maximum = 0;
            for (unsigned a : residues) {
                unsigned up = a + 2 < p ? a + 2 : a + 2 - p;
                unsigned down = a >= 2 ? a - 2 : a + p - 2;
                maximum = std::max(maximum, unsigned(large_counts[a] +
                                   std::max(large_counts[up], large_counts[down])));
            }
            for (auto a : residues) large_counts[a] = 0;
            cert.global_caps.push_back(maximum);
            if (cert.prefix_depth && maximum > untested_max)
                cert.high_rows.push_back({p, residues});
        }
    }
    std::sort(cert.global_caps.begin(), cert.global_caps.end(), std::greater<unsigned>());
    cert.global_caps.resize(k_max);
    std::vector<unsigned short> ids(rights.size());
    std::iota(ids.begin(), ids.end(), 0);
    cert.visit(0, ids, 0);
    u64 wanted_leaves = 1;
    for (unsigned j = 0; j < cert.split; ++j) wanted_leaves *= cert.rows[j].p + 1;
    if (cert.leaves != wanted_leaves) throw std::runtime_error("A residue case was lost");
    std::cout << "# rights=" << rights.size() << " split=" << cert.split
              << " split_cases=" << cert.leaves << " conditional_limit=" << conditional_limit
              << " tested_prime_limit=" << cert.max_tested << " prefix_depth=" << cert.prefix_depth
              << " unused_large_prime_cap="
              << untested_max << "\nk\tat_least\n";
    for (unsigned k = 0; k <= k_max; ++k) {
        std::cout << k << '\t' << cert.lower[k] << '\n';
        if (!cert.lower[k]) break;
    }
    if (cert.goal_m) {
        std::cout << "# extra_depth=" << cert.final_depth << " k=" << cert.goal_k
                  << " survivors=" << cert.goal_m << " additional_splits=" << cert.additional_splits
                  << " checked=" << unsigned(cert.unresolved == 0) << '\n';
        if (cert.unresolved) return 1;
    }
}

