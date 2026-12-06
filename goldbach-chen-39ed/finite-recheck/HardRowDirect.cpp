#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using u32 = std::uint32_t;
using u64 = std::uint64_t;
using i64 = std::int64_t;

constexpr u32 step = 1050;
constexpr u32 exact = 1u << 16;
constexpr u32 both = exact + 1;
constexpr u32 slab_size = 1u << 25;

struct Window {
    u64 x, first_q, last_q;
};

constexpr Window large{3000000000000ULL, 2500000648547ULL, 2501313218897ULL};
constexpr Window small{1000000000ULL, 833600897, 874515197};

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

u32 square_root(u64 value) {
    u32 root = static_cast<u32>(std::sqrt(static_cast<double>(value)));
    while (u64(root + 1) * (root + 1) <= value) ++root;
    while (u64(root) * root > value) --root;
    return root;
}

std::vector<u32> make_primes(u32 limit) {
    std::vector<u32> smallest(limit + 1), primes;
    for (u32 n = 2; n <= limit; ++n) {
        if (!smallest[n]) { smallest[n] = n; primes.push_back(n); }
        for (u32 p : primes) {
            u64 product = u64(n) * p;
            if (product > limit || p > smallest[n]) break;
            smallest[product] = p;
        }
    }
    return primes;
}

u32 inverse(u32 a, u32 prime) {
    i64 r = prime, s = a % prime, x = 0, y = 1;
    while (s) {
        i64 k = r / s, next_r = r - k * s, next_x = x - k * y;
        r = s; s = next_r; x = y; y = next_x;
    }
    require(r == 1, "Non-invertible progression step");
    return static_cast<u32>((x % prime + prime) % prime);
}

u32 first_multiple_index(u64 first, u32 p, u32 inv) {
    return static_cast<u32>(u64((p - first % p) % p) * inv % p);
}

bool prime_by_division(u64 n, const std::vector<u32>& primes) {
    for (u32 p : primes) {
        if (u64(p) * p > n) return n > 1;
        if (n % p == 0) return false;
    }
    throw std::runtime_error("Trial prime table too short");
}

std::vector<u64> factors(u64 n, const std::vector<u32>& primes) {
    std::vector<u64> result;
    for (u32 p : primes) {
        if (u64(p) * p > n) break;
        while (n % p == 0) {
            result.push_back(p);
            n /= p;
        }
    }
    if (n > 1) result.push_back(n);
    return result;
}

struct Right {
    u64 q;
    u32 offset;
    bool conservative;
};

void strike_composites(u64 first, u32 stride, std::vector<char>& flags,
                       const std::vector<u32>& primes) {
    u64 last = first + u64(stride) * (flags.size() - 1);
    require(first > square_root(last), "Prime progression too close to zero");
    for (u32 p : primes) {
        if (u64(p) * p > last) break;
        if (stride % p == 0) {
            require(first % p != 0, "Wheel divides a purported prime form");
            continue;
        }
        u32 index = first_multiple_index(first, p, inverse(stride, p));
        for (size_t i = index; i < flags.size(); i += p) flags[i] = false;
    }
}

std::vector<Right> build_rights(const Window& w, const std::vector<u32>& primes,
                                u32 row = 647, bool check_endpoints = true) {
    require(w.first_q % step == row && w.last_q % step == row &&
            6 * w.first_q > 5 * w.x && 8 * (w.last_q + 6) <= 7 * w.x,
            "Right interval or progression mismatch");
    const u32 forced = row % 5 == 2 ? 8 : 2, free = 10 - forced;
    require((w.first_q + forced) % 5 == 0, "Missing forced factor five");
    size_t count = (w.last_q - w.first_q) / step + 1;
    std::vector<char> flags(count, true);
    strike_composites(w.first_q, step, flags, primes);
    strike_composites(w.first_q + 6, step, flags, primes);
    strike_composites((w.first_q + forced) / 5, step / 5, flags, primes);
    std::vector<Right> result;
    const u32 parent_bound = square_root(7 * w.x / 8 - 6 + free);
    for (size_t i = 0; i < count; ++i) {
        if (!flags[i]) continue;
        u64 q = w.first_q + step * i;
        auto companion = factors(q + free, primes);
        if (companion.size() > 2) continue;
        require(prime_by_division(q, primes) && prime_by_division(q + 6, primes) &&
                prime_by_division((q + forced) / 5, primes), "Right primality cross-check failed");
        bool conservative = companion.size() == 1 || companion.back() > parent_bound;
        result.push_back({q, static_cast<u32>((w.last_q - q) / step), conservative});
    }
    require(!result.empty() && result.size() < 65536, "Bad right bank size");
    if (check_endpoints) require(result.front().q == w.first_q && result.back().q == w.last_q,
                                "Right endpoints mismatch");
    return result;
}

struct DivisorRow {
    u32 prime, prime_root, companion_root;
};

std::vector<DivisorRow> make_divisors(u64 first, u32 bound, const std::vector<u32>& primes) {
    std::vector<DivisorRow> rows;
    for (u32 p : primes) {
        if (p > bound) break;
        if (step % p == 0) {
            require(first % p && (first + 2) % p, "A wheel prime divides the left forms");
            continue;
        }
        u32 inv = inverse(step, p);
        rows.push_back({p, first_multiple_index(first, p, inv),
                        first_multiple_index(first + 2, p, inv)});
    }
    return rows;
}

u32 local_root(u32 root, u32 prime, u64 begin) {
    u32 shift = static_cast<u32>(begin % prime);
    return root >= shift ? root - shift : root + prime - shift;
}

// The smallest possible product of three factors exceeding the cube root exceeds the number.
// Given any small factor a of the companion, test whether its quotient has a proper prime factor.
void left_chunk(u64 global_first, u64 begin, u32 length, u64 global_maximum,
                const std::vector<DivisorRow>& rows, u32* out) {
    std::vector<std::uint16_t> small_factor(length);
    std::fill_n(out, length, both);
    u64 first = global_first + step * begin;
    u64 last = first + u64(step) * (length - 1);
    u32 global_bound = square_root(global_maximum + 2);
    for (const auto& row : rows) {
        u32 p = row.prime;
        if (u64(p) * p > last) break;
        for (u32 i = local_root(row.prime_root, p, begin); i < length; i += p) out[i] = 0;
    }
    for (const auto& row : rows) {
        u32 p = row.prime;
        if (u64(p) * p * p > last + 2) break;
        require(p <= std::numeric_limits<std::uint16_t>::max(), "Small factor overflow");
        for (u32 i = local_root(row.companion_root, p, begin); i < length; i += p)
            small_factor[i] = static_cast<std::uint16_t>(p);
    }
    for (const auto& row : rows) {
        u32 p = row.prime;
        const u64 balanced_limit = u64(p) * global_bound;
        for (u32 i = local_root(row.companion_root, p, begin); i < length; i += p) {
            if (!out[i]) continue;
            u64 t = first + u64(step) * i + 2;
            u32 a = small_factor[i];
            if (a && (a != p || t % (u64(p) * p) == 0) && t > u64(a) * p) {
                out[i] = 0;
            } else if (t <= balanced_limit) {
                // If the number later passes exact P2, both prime factors were <= global_bound.
                out[i] = exact;
            }
        }
    }
}
struct Stats {
    u64 minimum = 65536, min_n = 0, min_count = 0, maximum = 0, total = 0;
    u64 below8 = 0, below32 = 0, first_below8 = 0;

    void add(u32 value, u64 n) {
        if (value < minimum) { minimum = value; min_n = n; min_count = 0; }
        if (value == minimum) ++min_count;
        if (value < 8) { if (!below8) first_below8 = n; ++below8; }
        if (value < 32) ++below32;
        maximum = std::max(maximum, u64(value));
        total += value;
    }

    void merge(const Stats& s) {
        if (s.minimum < minimum) { minimum = s.minimum; min_n = s.min_n; min_count = 0; }
        if (s.minimum == minimum) min_count += s.min_count;
        if (!below8 && s.below8) first_below8 = s.first_below8;
        below8 += s.below8; below32 += s.below32;
        maximum = std::max(maximum, s.maximum); total += s.total;
    }
};

void add_all(u32* __restrict counts, const u32* __restrict left, u32 width) {
    for (u32 i = 0; i < width; ++i) counts[i] += left[i];
}

void add_exact(u32* __restrict counts, const u32* __restrict left, u32 width) {
    for (u32 i = 0; i < width; ++i) counts[i] += left[i] & exact;
}

struct Event { u32 position; int sign; bool conservative; };

void check_totals(const std::vector<u32>& left, const std::vector<Right>& rights,
                  u32 length, const Stats& true_stats, const Stats& restricted_stats) {
    std::vector<Event> ends;
    for (const auto& r : rights) {
        ends.push_back({r.offset, -1, r.conservative});
        ends.push_back({r.offset + length, 1, r.conservative});
    }
    std::sort(ends.begin(), ends.end(), [](auto a, auto b){ return a.position < b.position; });
    i64 true_sum = 0, restricted_sum = 0, true_run = 0, restricted_run = 0;
    u32 pos = 0;
    for (auto e : ends) {
        require(e.position <= left.size(), "Prefix endpoint out of range");
        for (; pos < e.position; ++pos) {
            true_run += left[pos] >> 16;
            restricted_run += left[pos] & 1;
        }
        true_sum += e.sign * true_run;
        if (e.conservative) restricted_sum += e.sign * restricted_run;
    }
    require(true_sum == static_cast<i64>(true_stats.total) &&
            restricted_sum == static_cast<i64>(restricted_stats.total), "Prefix totals disagree");
}

void check_samples(const std::vector<u32>& left, u64 first, const std::vector<u32>& primes,
                   u32 parent_bound, u64 salt) {
    constexpr u64 multiplier = 6364136223846793005ULL;
    for (int i = 0; i < 160; ++i) {
        salt = salt * multiplier + 1;
        u32 pos = static_cast<u32>(salt % left.size());
        u64 p = first + u64(pos) * step;
        u32 expected = 0;
        if (prime_by_division(p, primes)) {
            const auto f = factors(p + 2, primes);
            if (f.size() <= 2) {
                expected = exact;
                if (f.size() == 1 || f.back() > parent_bound) ++expected;
            }
        }
        require(expected == left[pos], "Independent left factorization sample disagrees");
    }
}

void print_stats(const Stats& s) {
    std::cout << '\t' << s.minimum << '\t' << s.min_n << '\t' << s.min_count
              << '\t' << s.maximum << '\t' << s.total << '\t' << s.below8
              << '\t' << s.first_below8 << '\t' << s.below32;
}

void solve(const Window& w, u32 first_slab, u32 requested_slabs) {
    // n=16+1050k. Work directly with k bounds and then reconstruct the endpoints.
    u64 kmin = (w.x + w.x / 2 - 16) / step + 1;
    u64 kmax = (2 * w.x - 16) / step;
    u64 first_n = 16 + step * kmin, total_n = kmax - kmin + 1;
    u64 first_p = first_n - w.last_q, max_p = 16 + step * kmax - w.first_q;
    u32 width_q = static_cast<u32>((w.last_q - w.first_q) / step);
    const auto primes = make_primes(square_root(2 * w.x + 8) + 1);
    require(u64(primes.back()) * primes.back() > std::max(max_p + 2, w.last_q + 8),
            "Prime list does not reach the trial-factor ceiling");
    const auto rights = build_rights(w, primes);
    const auto rows = make_divisors(first_p, square_root(max_p + 2), primes);
    u32 right_restricted = static_cast<u32>(std::count_if(rights.begin(), rights.end(),
                                           [](const auto& r){return r.conservative;}));
    std::cout << "# X=" << w.x << " first_n=" << first_n << " last_n=" << 16 + step * kmax
              << " targets=" << total_n << " qlo=" << w.first_q << " qhi=" << w.last_q
              << " rights_exact=" << rights.size() << " rights_restricted=" << right_restricted
              << " slab_size=" << slab_size << '\n';
    std::cout << "# section\tslab\tfirst_n\tcount"
              << "\texact_min\texact_min_n\texact_min_count\texact_max\texact_total"
              << "\texact_below8\texact_first_below8\texact_below32"
              << "\trestricted_min\trestricted_min_n\trestricted_min_count\trestricted_max"
              << "\trestricted_total\trestricted_below8\trestricted_first_below8"
              << "\trestricted_below32" << std::endl;
    u32 slabs = static_cast<u32>((total_n + slab_size - 1) / slab_size);
    require(first_slab < slabs && requested_slabs, "Slab selection empty");
    u32 stop = first_slab + std::min(requested_slabs, slabs - first_slab);
    Stats all_true, all_restricted;
    u64 observed = 0;
    for (u32 slab = first_slab; slab < stop; ++slab) {
        const u64 base = u64(slab) * slab_size;
        const u32 len = static_cast<u32>(std::min<u64>(slab_size, total_n - base));
        const u32 left_len = len + width_q;
        std::vector<u32> left(left_len);
        constexpr u32 sieve_block = 1u << 18;
        for (u32 pos = 0; pos < left_len; pos += sieve_block) {
            const u32 chunk = std::min(sieve_block, left_len - pos);
            left_chunk(first_p, base + pos, chunk, max_p, rows, left.data() + pos);
        }
        check_samples(left, first_p + base * step, primes, square_root(max_p + 2),
                      81241 + u64(slab) * 2347);
        constexpr u32 batch = 1u << 12;
        std::vector<u32> counts(batch);
        Stats true_stats, restricted_stats;
        for (u32 pos = 0; pos < len; pos += batch) {
            const u32 width = std::min(batch, len - pos);
            std::fill_n(counts.data(), width, 0u);
            for (const auto& r : rights) {
                const u32* shifted = left.data() + pos + r.offset;
                if (r.conservative) add_all(counts.data(), shifted, width);
                else add_exact(counts.data(), shifted, width);
            }
            for (u32 i = 0; i < width; ++i) {
                u64 n = first_n + (base + pos + i) * step;
                true_stats.add(counts[i] >> 16, n);
                restricted_stats.add(counts[i] & 65535, n);
            }
        }
        check_totals(left, rights, len, true_stats, restricted_stats);
        std::cout << "slab\t" << slab << '\t' << first_n + base * step << '\t' << len;
        print_stats(true_stats); print_stats(restricted_stats); std::cout << std::endl;
        all_true.merge(true_stats); all_restricted.merge(restricted_stats); observed += len;
    }
    std::cout << "summary\t" << first_slab << '\t' << first_n + u64(first_slab) * slab_size * step
              << '\t' << observed;
    print_stats(all_true); print_stats(all_restricted); std::cout << std::endl;
}

int main(int argc, char** argv) {
    try {
        require(argc >= 2 && argc <= 4, "Usage: HardRowDirect (small|large) [first_slab [num_slabs]], or rights");
        std::string scale = argv[1];
        if (scale == "bank") {
            require(argc == 3, "bank needs one right class");
            u32 row = static_cast<u32>(std::stoul(argv[2]));
            require(row == 347 || row == 353 || row == 647 || row == 653, "Invalid right class");
            Window w = large;
            w.first_q += (row + step - w.first_q % step) % step;
            w.last_q -= (w.last_q % step + step - row) % step;
            auto primes = make_primes(square_root(2 * w.x + 8) + 1);
            for (const auto& r : build_rights(w, primes, row, false)) std::cout << r.q << '\n';
            return 0;
        }
        if (scale == "rights") {
            require(argc == 2, "rights takes no arguments");
            auto primes = make_primes(square_root(2 * large.x + 8) + 1);
            for (const auto& r : build_rights(large, primes)) std::cout << r.q << '\n';
            return 0;
        }
        require(scale == "small" || scale == "large", "Unknown scale");
        u32 first_slab = argc > 2 ? static_cast<u32>(std::stoul(argv[2])) : 0;
        u32 num_slabs = argc > 3 ? static_cast<u32>(std::stoul(argv[3])) :
                                   std::numeric_limits<u32>::max();
        solve(scale == "small" ? small : large, first_slab, num_slabs);
        return 0;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n'; return 1;
    }
}


