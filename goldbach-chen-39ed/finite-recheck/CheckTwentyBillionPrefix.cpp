// 64-bit prefix adaptation of normal-sol/CheckChen39FullPrefix.cpp.
// The portable SPF seed inventory is independent of the segmented left bitmap.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <optional>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

namespace {
using u64 = std::uint64_t;
using i64 = std::int64_t;

constexpr u64 full_word = ~u64{0};
constexpr std::size_t chen_block_bits = 1 << 20;
constexpr std::size_t target_block_words = 1 << 15;

u64 sqrt_floor(u64 n) {
    auto root = static_cast<u64>(std::sqrt(static_cast<double>(n)));
    while ((root + 1) * (root + 1) <= n) {
        ++root;
    }
    while (root * root > n) {
        --root;
    }
    return root;
}

class OddPrimes {
public:
    explicit OddPrimes(u64 limit)
        : limit_(limit), bits_(((limit + 1) / 2 + 63) / 64, full_word) {
        if (bits_.empty()) {
            return;
        }
        clear(1);
        for (u64 p = 3; p * p <= limit_; p += 2) {
            if (!contains(p)) {
                continue;
            }
            for (u64 multiple = p * p; multiple <= limit_; multiple += 2 * p) {
                clear(multiple);
            }
        }
    }

    bool contains(u64 n) const {
        if (n == 2) {
            return n <= limit_;
        }
        return n >= 3 && n <= limit_ && (n & 1) &&
            ((bits_[n / 128] >> ((n / 2) % 64)) & 1);
    }

private:
    void clear(u64 odd) {
        bits_[odd / 128] &= ~(u64{1} << ((odd / 2) % 64));
    }

    u64 limit_;
    std::vector<u64> bits_;
};

struct SievePrime {
    u64 value;
    u64 inverse_six;
};

std::vector<SievePrime> sieve_primes(u64 top) {
    OddPrimes small(top);
    std::vector<SievePrime> result;
    for (u64 p = 5; p <= top; p += 2) {
        if (small.contains(p)) {
            const u64 multiplier = (p % 6 == 1) ? 5 : 1;
            result.push_back({p, (1 + multiplier * p) / 6});
        }
    }
    return result;
}

u64 first_composite_offset(u64 first, const SievePrime& prime) {
    const u64 p = prime.value;
    u64 offset = ((p - first % p) * prime.inverse_six) % p;
    const u64 first_multiple = first + 6 * offset;
    if (first_multiple < p * p) {
        const u64 missing = p * p - first_multiple;
        offset += p * ((missing + 6 * p - 1) / (6 * p));
    }
    return offset;
}

std::vector<u64> chen_five(u64 limit, unsigned workers) {
    // All companions of 6j+5 are 1 mod 6, so a prime divisor is at least 5.
    const OddPrimes quotient_primes((limit + 2) / 5);
    const auto primes = sieve_primes(sqrt_floor(limit + 2));
    const std::size_t count = limit >= 5 ? (limit - 5) / 6 + 1 : 0;
    std::vector<u64> bitmap((count + 63) / 64, 0);
    std::atomic<std::size_t> next{0};

    auto sieve_segments = [&] {
        std::vector<std::uint8_t> prime;
        std::vector<std::uint32_t> factor;
        while (true) {
            const std::size_t begin = next.fetch_add(chen_block_bits, std::memory_order_relaxed);
            if (begin >= count) {
                break;
            }
            const std::size_t length = std::min(chen_block_bits, count - begin);
            const u64 first = 6 * u64{begin} + 5;
            const u64 last = first + 6 * (length - 1);
            prime.assign(length, 1);
            factor.assign(length, 0);

            for (const auto& d : primes) {
                if (d.value * d.value > last + 2) {
                    break;
                }
                for (u64 i = first_composite_offset(first, d); i < length; i += d.value) {
                    prime[i] = 0;
                }
                for (u64 i = first_composite_offset(first + 2, d); i < length; i += d.value) {
                    // Any prime divisor is sufficient for the P2 test.
                    factor[i] = static_cast<std::uint32_t>(d.value);
                }
            }

            for (std::size_t offset = 0; offset < length; offset += 64) {
                u64 word = 0;
                for (std::size_t i = offset; i < std::min(offset + 64, length); ++i) {
                    if (prime[i] &&
                        (factor[i] == 0 || quotient_primes.contains((first + 6 * i + 2) / factor[i]))) {
                        word |= u64{1} << (i - offset);
                    }
                }
                bitmap[(begin + offset) / 64] = word;
            }
        }
    };

    std::vector<std::jthread> threads;
    for (unsigned i = 0; i < workers; ++i) {
        threads.emplace_back(sieve_segments);
    }
    for (auto& thread : threads) {
        thread.join();
    }
    return bitmap;
}

u64 read_word(const std::vector<u64>& bitmap, i64 index) {
    if (index < 0 || static_cast<u64>(index) >= bitmap.size()) {
        return 0;
    }
    return bitmap[static_cast<std::size_t>(index)];
}

bool chen_five_at(const std::vector<u64>& bitmap, u64 p) {
    if (p < 5 || p % 6 != 5) {
        return false;
    }
    const u64 j = (p - 5) / 6;
    return (read_word(bitmap, static_cast<i64>(j / 64)) >> (j % 64)) & 1;
}

std::vector<u64> right_five(u64 seed_limit, const std::vector<u64>& chen) {
    const u64 bound = seed_limit + 8;
    std::vector<std::uint32_t> least(bound + 1, 0);
    for (u64 s = 2; s <= bound; ++s) {
        if (least[s]) {
            continue;
        }
        least[s] = static_cast<std::uint32_t>(s);
        for (u64 m = s * s; m <= bound; m += s) {
            if (least[m] == 0) {
                least[m] = static_cast<std::uint32_t>(s);
            }
        }
    }
    const auto independently_chen = [&](u64 m) {
        const u64 c = m + 2;
        const u64 quotient = c / least[c];
        return least[m] == m && (quotient == 1 || least[quotient] == quotient);
    };
    std::vector<u64> right;
    for (u64 q = 5; q <= seed_limit; q += 6) {
        const bool independent = independently_chen(q) && independently_chen(q + 6);
        const bool from_left = chen_five_at(chen, q) && chen_five_at(chen, q + 6);
        if (independent != from_left) {
            throw std::runtime_error("seed tables disagree at " + std::to_string(q));
        }
        if (independent) {
            right.push_back(q);
        }
    }
    return right;
}

u64 first_prime_factor(u64 n) {
    if (n < 2) {
        return n;
    }
    if (n % 2 == 0) {
        return 2;
    }
    if (n % 3 == 0) {
        return 3;
    }
    for (u64 d = 5; d * d <= n; d += 6) {
        if (n % d == 0) {
            return d;
        }
        if ((d + 2) * (d + 2) <= n && n % (d + 2) == 0) {
            return d + 2;
        }
    }
    return n;
}

bool trial_chen(u64 p) {
    if (p < 2 || first_prime_factor(p) != p) {
        return false;
    }
    const u64 m = p + 2;
    const u64 prime = first_prime_factor(m);
    const u64 quotient = m / prime;
    return quotient == 1 || first_prime_factor(quotient) == quotient;
}

bool trial_witness(u64 n, u64 q) {
    return q <= n && trial_chen(q) && trial_chen(q + 6) && trial_chen(n - q);
}

std::vector<u64> trial_all(u64 n) {
    std::vector<u64> witnesses;
    for (u64 q = 0; q <= n; ++q) {
        if (trial_witness(n, q)) {
            witnesses.push_back(static_cast<u64>(q));
        }
    }
    return witnesses;
}

std::vector<u64> complete_search(u64 n, const std::vector<u64>& right, const std::vector<u64>& chen) {
    std::vector<u64> witnesses;
    for (const u64 q : right) {
        if (u64{q} + 5 > n) {
            break;
        }
        if (chen_five_at(chen, n - q)) {
            witnesses.push_back(q);
            if (witnesses.size() == 3) {
                break;
            }
        }
    }
    // If the small catalogue did not saturate, inspect every further physical
    // candidate up to n-5 in the full-width bitmap. This supplies complete
    // capped counts even if a future target requires a large right endpoint.
    if (witnesses.size() < 3) {
        const u64 first = right.empty() ? 5 : right.back() + 6;
        for (u64 q = first; q + 5 <= n && witnesses.size() < 3; q += 6) {
            if (chen_five_at(chen, q) && chen_five_at(chen, q + 6) && chen_five_at(chen, n - q)) {
                witnesses.push_back(q);
            }
        }
    }
    // Neither 2 nor 3 can be a right endpoint in a valid pair. The only
    // left endpoint outside 5 mod 6 is p=3, with q=n-3 in 1 mod 6.
    if (witnesses.size() < 3 && trial_witness(n, n - 3)) {
        witnesses.push_back(n - 3);
    }
    for (const u64 q : witnesses) {
        if (!trial_witness(n, q)) {
            throw std::runtime_error("witness failed trial division at n=" + std::to_string(n));
        }
    }
    return witnesses;
}

u64 valid_bits(u64 remaining) {
    return remaining >= 64 ? full_word : (u64{1} << remaining) - 1;
}

struct TargetResult {
    u64 n;
    std::vector<u64> right_endpoints;
};

struct Coverage {
    std::array<u64, 4> capped_counts{};
    std::vector<TargetResult> below_three;
    std::vector<TargetResult> fallback_samples;
    u64 from_seeds = 0;
    u64 fallback_targets = 0;
    u64 largest_used_seed = 0;
    u64 largest_used_seed_at_n = 0;
};

Coverage cover(u64 targets, const std::vector<u64>& right, std::size_t seed_count,
               const std::vector<u64>& chen, std::ostream* report) {
    Coverage summary;
    const u64 total_words = (targets + 63) / 64;
    std::vector<u64> once(target_block_words), twice(target_block_words), thrice(target_block_words);
    std::vector<std::size_t> active(target_block_words);
    if (report) {
        *report << "first_n,last_n,complete_from_seeds,capped_0,capped_1,capped_2,capped_3,last_seed_with_progress\n";
    }

    for (u64 start = 0; start < total_words; start += target_block_words) {
        const auto words = static_cast<std::size_t>(std::min(total_words - start, u64{target_block_words}));
        const u64 block_last = std::min(targets, 64 * (start + words)) - 1;
        const u64 block_size = block_last + 1 - 64 * start;
        std::fill_n(once.begin(), words, 0);
        std::fill_n(twice.begin(), words, 0);
        std::fill_n(thrice.begin(), words, 0);
        thrice[words - 1] = ~valid_bits(block_last + 1 - 64 * (start + words - 1));
        std::iota(active.begin(), active.begin() + words, std::size_t{0});
        std::size_t active_count = words;
        u64 last_progress = 0;

        for (std::size_t seed = 0; seed < seed_count && active_count; ++seed) {
            const u64 q = right[seed];
            // p=6j+5, q=6s+5, n=6k+4 give k=j+s+1.
            const u64 shift = (u64{q} + 1) / 6;
            if (shift > block_last) {
                break;
            }
            const i64 source = static_cast<i64>(start) - static_cast<i64>(shift / 64);
            const auto residual = static_cast<unsigned>(shift % 64);
            std::size_t keep = 0;
            std::optional<u64> new_third_at;
            for (std::size_t i = 0; i < active_count; ++i) {
                const std::size_t j = active[i];
                const i64 index = source + static_cast<i64>(j);
                u64 hits = read_word(chen, index) << residual;
                if (residual) {
                    hits |= read_word(chen, index - 1) >> (64 - residual);
                }
                const u64 newly_complete = ~thrice[j] & twice[j] & hits;
                thrice[j] |= twice[j] & hits;
                twice[j] |= once[j] & hits;
                once[j] |= hits;
                if (newly_complete && !new_third_at) {
                    new_third_at = 64 * (start + j) + std::countr_zero(newly_complete);
                }
                if (thrice[j] != full_word) {
                    active[keep++] = j;
                }
            }
            active_count = keep;
            if (new_third_at) {
                last_progress = q;
                if (q > summary.largest_used_seed) {
                    summary.largest_used_seed = q;
                    summary.largest_used_seed_at_n = 6 * *new_third_at + 4;
                }
            }
        }

        std::array<u64, 4> counts{};
        u64 fallback = 0;
        for (std::size_t i = 0; i < active_count; ++i) {
            const std::size_t j = active[i];
            u64 pending = ~thrice[j];
            while (pending) {
                const u64 k = 64 * (start + j) + std::countr_zero(pending);
                const auto n = 6 * k + 4;
                auto witnesses = complete_search(n, right, chen);
                ++fallback;
                ++counts[witnesses.size()];
                if (summary.fallback_samples.size() < 16) {
                    summary.fallback_samples.push_back({n, witnesses});
                }
                if (witnesses.size() < 3) {
                    // A failure is certified a second time over the complete
                    // q<=n range, independently of either sieve bitmap.
                    if (witnesses != trial_all(n)) {
                        throw std::runtime_error("exhaustive trial search disagreed at n=" + std::to_string(n));
                    }
                    summary.below_three.push_back({n, std::move(witnesses)});
                }
                pending &= pending - 1;
            }
        }
        summary.fallback_targets += fallback;
        summary.from_seeds += block_size - fallback;
        counts[3] += block_size - fallback;
        for (std::size_t i = 0; i < counts.size(); ++i) {
            summary.capped_counts[i] += counts[i];
        }
        if (report) {
            *report << (6 * 64 * start + 4) << ',' << (6 * block_last + 4) << ','
                    << (block_size - fallback);
            for (const u64 count : counts) {
                *report << ',' << count;
            }
            *report << ',' << last_progress << '\n';
        }
        if ((start / target_block_words) % 32 == 0 || start + words == total_words) {
            std::cerr << "covered through " << (6 * block_last + 4) << "; fallback targets so far "
                      << summary.fallback_targets << '\n';
        }
    }
    if (std::accumulate(summary.capped_counts.begin(), summary.capped_counts.end(), u64{0}) != targets) {
        throw std::runtime_error("incomplete target partition");
    }
    return summary;
}

void print_target(const TargetResult& result) {
    std::cout << "{\"n\":" << result.n << ",\"p_q_t\":[";
    bool first = true;
    for (const u64 q : result.right_endpoints) {
        if (!first) {
            std::cout << ',';
        }
        first = false;
        std::cout << '[' << result.n - q << ',' << q << ',' << u64{q} + 6 << ']';
    }
    std::cout << "]}";
}

void print_summary(u64 top, u64 targets, u64 seed_ceiling, std::size_t seed_count, unsigned workers,
                   const Coverage& coverage, const std::vector<u64>& right, const std::vector<u64>& chen) {
    std::optional<u64> last_zero;
    for (const auto& result : coverage.below_three) {
        if (result.right_endpoints.empty()) {
            last_zero = result.n;
        }
    }
    const auto last_deficient = coverage.below_three.empty()
        ? std::optional<u64>{} : std::optional<u64>{coverage.below_three.back().n};
    const auto last_target = 6 * (targets - 1) + 4;

    std::cout << "{\n\"top\":" << top << ",\n\"last_target\":" << last_target
              << ",\n\"targets\":" << targets << ",\n\"worker_threads\":" << workers
              << ",\n\"small_right_five_count\":" << right.size() << ",\n\"seed_ceiling\":" << seed_ceiling
              << ",\n\"seed_count\":" << seed_count << ",\n\"at_least_three_from_seeds\":" << coverage.from_seeds
              << ",\n\"fallback_targets\":" << coverage.fallback_targets << ",\n\"capped_counts\":[";
    for (std::size_t i = 0; i < coverage.capped_counts.size(); ++i) {
        if (i != 0) {
            std::cout << ',';
        }
        std::cout << coverage.capped_counts[i];
    }
    const auto print_optional = [](std::optional<u64> number) {
        std::cout << (number ? std::to_string(*number) : "null");
    };
    std::cout << "],\n\"last_zero\":";
    print_optional(last_zero);
    std::cout << ",\n\"last_below_three\":";
    print_optional(last_deficient);
    std::cout << ",\n\"least_target_with_at_least_one_thereafter\":";
    print_optional(!last_zero ? std::optional<u64>{4}
                              : (u64{*last_zero} + 6 <= last_target ? std::optional<u64>{*last_zero + 6} : std::nullopt));
    std::cout << ",\n\"least_target_with_at_least_three_thereafter\":";
    print_optional(!last_deficient ? std::optional<u64>{4}
                                   : (u64{*last_deficient} + 6 <= last_target
                                         ? std::optional<u64>{*last_deficient + 6} : std::nullopt));
    std::cout << ",\n\"largest_used_seed\":" << coverage.largest_used_seed
              << ",\n\"largest_used_seed_record\":";
    if (coverage.largest_used_seed) {
        const u64 n = coverage.largest_used_seed_at_n;
        print_target({n, complete_search(n, right, chen)});
    } else {
        std::cout << "null";
    }
    std::cout << ",\n\"fallback_samples\":[";
    for (std::size_t i = 0; i < coverage.fallback_samples.size(); ++i) {
        if (i != 0) {
            std::cout << ',';
        }
        std::cout << '\n';
        print_target(coverage.fallback_samples[i]);
    }
    std::cout << "],\n\"below_three\":[";
    for (std::size_t i = 0; i < coverage.below_three.size(); ++i) {
        if (i != 0) {
            std::cout << ',';
        }
        std::cout << '\n';
        print_target(coverage.below_three[i]);
    }
    std::cout << "],\n\"edge_witnesses\":[";
    std::vector<u64> edge{last_target};
    for (const u64 boundary : {750'000'000ULL, 999'999'999ULL, 4'294'967'287ULL,
                               4'294'967'296ULL, 10'000'000'000ULL, 15'000'000'000ULL}) {
        const u64 below = boundary - (boundary - 4) % 6;
        for (const u64 n : {below, below + 6}) {
            if (n >= 4 && n <= last_target) {
                edge.push_back(n);
            }
        }
    }
    if (last_zero && u64{*last_zero} + 6 <= last_target) {
        edge.push_back(*last_zero + 6);
    }
    if (last_deficient && u64{*last_deficient} + 6 <= last_target) {
        edge.push_back(*last_deficient + 6);
    }
    if (last_target >= 10) {
        edge.push_back(last_target - 6);
    }
    std::sort(edge.begin(), edge.end());
    edge.erase(std::unique(edge.begin(), edge.end()), edge.end());
    for (std::size_t i = 0; i < edge.size(); ++i) {
        if (i != 0) {
            std::cout << ',';
        }
        std::cout << '\n';
        print_target({edge[i], complete_search(edge[i], right, chen)});
    }
    std::cout << "]\n}\n";
}
} // namespace

int main(int argc, char** argv) {
    try {
        if (argc > 5) {
            throw std::runtime_error("usage: CheckTwentyBillionPrefix [top [seed_ceiling [threads [coverage.csv]]]]");
        }
        const u64 top = argc > 1 ? std::stoull(argv[1]) : 20'000'000'000ULL;
        const u64 seed_ceiling = argc > 2 ? std::stoull(argv[2]) : 2'000'000ULL;
        const u64 workers = argc > 3 ? std::stoull(argv[3]) : 2;
        if (top < 4 || top > 20'000'000'000ULL || seed_ceiling > 2'000'000ULL || workers < 1 || workers > 4) {
            throw std::runtime_error("top must be in [4,20000000000], seed ceiling <= 2000000, threads in [1,4]");
        }

        const u64 targets = (top - 4) / 6 + 1;
        const auto chen = chen_five(top + 6, static_cast<unsigned>(workers));
        // Both positive examples really require an unsigned factor above 65535.
        for (const auto& probe : std::array<std::pair<u64,bool>,3>{{
                 {4'295'491'589ULL, true}, {4'295'360'519ULL, true}, {6'606'457'283ULL, false}}}) {
            if (probe.first <= top &&
                (chen_five_at(chen, probe.first) != probe.second || trial_chen(probe.first) != probe.second)) {
                throw std::runtime_error("wide prime-factor probe failed at " + std::to_string(probe.first));
            }
        }
        const auto right = right_five(std::min(top, seed_ceiling), chen);
        const auto seed_count = static_cast<std::size_t>(std::upper_bound(right.begin(), right.end(), seed_ceiling)
                                                         - right.begin());
        std::cerr << "built independently checked small right table " << right.size() << "; " << seed_count << " seeds\n";
        std::ofstream report;
        if (argc > 4) {
            report.open(argv[4]);
            if (!report) {
                throw std::runtime_error("cannot open coverage report");
            }
        }
        const auto result = cover(targets, right, seed_count, chen, argc > 4 ? &report : nullptr);
        if (report.is_open()) {
            report.flush();
            if (!report) {
                throw std::runtime_error("error writing coverage report");
            }
        }
        print_summary(top, targets, seed_ceiling, seed_count, static_cast<unsigned>(workers), result, right, chen);
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
