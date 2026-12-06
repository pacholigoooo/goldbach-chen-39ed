// Actual fixed-gap dyadic tests on the two compatible right wheels for n = 16 (mod 1050).
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <intrin.h>

using U64 = unsigned __int64;
constexpr int levels = 13;
constexpr int profiled_level = 7;
constexpr std::array<U64, 4> cofactor_edges{1024, 10000, 1000000, 100000000};
constexpr int bands = static_cast<int>(cofactor_edges.size()) + 1;
constexpr std::array<int, 30> small_primes{
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
    53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113
};

// Same deterministic 64-bit Miller–Rabin bases as SearchRightRuns.cpp.
U64 mul_mod(U64 a, U64 b, U64 m) {
    U64 high, rem;
    const U64 low = _umul128(a, b, &high);
    _udiv128(high, low, m, &rem);
    return rem;
}

U64 power_mod(U64 a, U64 exponent, U64 m) {
    U64 result = 1;
    for (; exponent; exponent >>= 1) {
        if (exponent & 1) result = mul_mod(result, a, m);
        a = mul_mod(a, a, m);
    }
    return result;
}

bool prime(U64 n) {
    if (n < 2) return false;
    for (int p : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}) {
        if (n % p == 0) return n == static_cast<U64>(p);
    }
    const int shifts = std::countr_zero(n - 1);
    for (U64 a : {2ull, 325ull, 9375ull, 28178ull, 450775ull, 9780504ull, 1795265022ull}) {
        if (a % n == 0) continue;
        U64 x = power_mod(a % n, (n - 1) >> shifts, n);
        if (x == 1 || x == n - 1) continue;
        for (int j = 1; j < shifts && x != n - 1; ++j) x = mul_mod(x, x, n);
        if (x != n - 1) return false;
    }
    return true;
}

U64 divisor(U64 n) {
    for (int p : small_primes) {
        if (n % p == 0) return p;
    }
    for (U64 c = 1;; ++c) {
        U64 a = 2, b = 2, g = 1;
        auto step = [&](U64 x) { return (mul_mod(x, x, n) + c) % n; };
        for (int j = 0; j < 65536 && g == 1; ++j) {
            a = step(a);
            b = step(step(b));
            g = std::gcd(a > b ? a - b : b - a, n);
        }
        if (g != 1 && g != n) return g;
    }
}

bool rough(U64 n, int cutoff) {
    for (int p : small_primes) {
        if (p > cutoff) return true;
        if (n % p == 0) return false;
    }
    return true;
}

bool p2(U64 n) {
    if (prime(n)) return true;
    const U64 d = divisor(n);
    return prime(d) && prime(n / d);
}

void factors(U64 n, std::vector<U64>& data) {
    if (n == 1) return;
    if (prime(n)) {
        data.push_back(n);
        return;
    }
    const U64 d = divisor(n);
    factors(d, data);
    factors(n / d, data);
}

struct Axis {
    bool is_prime = false;
    std::array<unsigned char, levels> passes{};
    std::array<unsigned char, bands> cofactor_count{};
    std::array<signed char, bands> cofactor_balance{};
};

Axis axis(U64 n) {
    std::vector<U64> data;
    factors(n, data);
    Axis out;
    out.is_prime = data.size() == 1;
    std::sort(data.begin(), data.end());
    data.erase(std::unique(data.begin(), data.end()), data.end());
    for (U64 r : data) {
        const U64 remainder = n / r - 1;
        const int depth = remainder == 0 ? levels : std::min(levels, std::countr_zero(remainder));
        for (int j = 0; j < depth; ++j) ++out.passes[j];
        if (remainder && depth > profiled_level) {
            const auto bin = std::upper_bound(cofactor_edges.begin(), cofactor_edges.end(), remainder+1) - cofactor_edges.begin();
            ++out.cofactor_count[bin];
            out.cofactor_balance[bin] += depth > profiled_level+1 ? 1 : -1;
        }
    }
    return out;
}

struct Right {
    U64 a;
    bool right_a;
    bool right_b;
    Axis left_exterior;
    Axis central;
    Axis right_exterior;
};

std::vector<Right> rights(U64 x, int cutoff) {
    const U64 lo = 5*x/6 + 1, hi = 7*x/8 - 12;
    std::vector<Right> out;
    for (U64 residue : {647ull, 347ull}) {
        const bool arm_a = residue == 647;
        for (U64 a = lo + (residue + 1050 - lo % 1050) % 1050; a <= hi; a += 1050) {
            const U64 outer = a + (arm_a ? 0 : 12);
            const U64 companion = outer + 2;
            if (!rough(a+6, cutoff) || !rough(outer, cutoff) || !rough(companion, cutoff)) continue;
            if (!prime((a+8)/5) || !p2(companion)) continue;
            out.push_back({a, arm_a, !arm_a, arm_a ? axis(a) : Axis{}, axis(a+6), arm_a ? Axis{} : axis(a+12)});
        }
    }
    return out;
}

struct Measure {
    U64 support = 0;
    U64 truth = 0;
    std::array<U64, levels> only_first{}, only_second{}, both_false{}, multi_single{};
    std::array<U64, bands> mixed_cofactor_count{};
    std::array<long long, bands> mixed_cofactor_balance{};
    void add(const Axis& first, const Axis& second) {
        ++support;
        if (first.is_prime && second.is_prime) {
            ++truth;
            return;
        }
        if (first.is_prime || second.is_prime) {
            const Axis& composite = first.is_prime ? second : first;
            for (int j = 0; j < bands; ++j) {
                mixed_cofactor_count[j] += composite.cofactor_count[j];
                mixed_cofactor_balance[j] += composite.cofactor_balance[j];
            }
        }
        for (int j = 0; j < levels; ++j) {
            if (first.is_prime) {
                only_first[j] += second.passes[j];
                if (second.passes[j] > 1) multi_single[j] += second.passes[j];
            } else if (second.is_prime) {
                only_second[j] += first.passes[j];
                if (first.passes[j] > 1) multi_single[j] += first.passes[j];
            } else {
                both_false[j] += first.passes[j] * second.passes[j];
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    const U64 x = std::strtoull(argv[1], nullptr, 10);
    const U64 sample = std::strtoull(argv[2], nullptr, 10);
    const int cutoff = std::atoi(argv[3]);
    if (x < 100000 || x > 1000000000000ull || !sample || sample > 4096 || cutoff < 7 || cutoff > 113) return 2;
    const auto points = rights(x, cutoff);
    std::cerr << "X " << x << " cutoff " << cutoff << " right entries " << points.size() << '\n';
    const U64 bound = x + x/2 + 1;
    const U64 start = bound + (16 + 1050 - bound % 1050) % 1050;
    const U64 rows = (2*x - start)/1050 + 1;
    std::cout << "X,n,arm,left,M,support,truth,only_first,only_second,both_false,multi_single";
    for (int j = 0; j < bands; ++j) std::cout << ",band_count_" << j << ",band_balance_" << j;
    std::cout << '\n';
    const U64 count = std::min(sample, rows);
    for (U64 i = 0; i < count; ++i) {
        const U64 n = start + 1050*((2*i+1)*rows/(2*count));
        std::array<std::array<Measure, 2>, 2> result;
        for (const auto& item : points) {
            if (item.right_a) {
                const U64 p = n - item.a;
                if (rough(p, cutoff) && rough(p+2, cutoff)) {
                    result[0][0].add(item.left_exterior, item.central);
                    if (prime(p) && p2(p+2)) result[0][1].add(item.left_exterior, item.central);
                }
            }
            if (item.right_b) {
                const U64 p = n - item.a - 6, v = (p+2)/5;
                if (rough(p, cutoff) && rough(v, cutoff)) {
                    result[1][0].add(item.central, item.right_exterior);
                    if (prime(p) && prime(v)) result[1][1].add(item.central, item.right_exterior);
                }
            }
        }
        for (int i_arm = 0; i_arm < 2; ++i_arm) {
            for (int left = 0; left < 2; ++left) {
                const auto& m = result[i_arm][left];
                for (int j = 0; j < levels; ++j) {
                    std::cout << x << ',' << n << ',' << "AB"[i_arm] << ',' << left << ',' << (2 << j)
                         << ',' << m.support << ',' << m.truth << ',' << m.only_first[j] << ',' << m.only_second[j]
                         << ',' << m.both_false[j] << ',' << m.multi_single[j];
                    for (int k = 0; k < bands; ++k) {
                        std::cout << ',' << (j == profiled_level ? m.mixed_cofactor_count[k] : 0)
                                  << ',' << (j == profiled_level ? m.mixed_cofactor_balance[k] : 0);
                    }
                    std::cout << '\n';
                }
            }
        }
    }
}
