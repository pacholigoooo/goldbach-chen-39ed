#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using u64 = std::uint64_t;

// Completely factor every integer in [lo,hi] by segmented trial division.
static std::vector<unsigned char> segment_omega(u64 lo, u64 hi) {
    std::uint32_t bound = static_cast<std::uint32_t>(std::sqrt(static_cast<long double>(hi)));
    while (u64(bound + 1) * (bound + 1) <= hi) ++bound;
    while (u64(bound) * bound > hi) --bound;
    std::vector<bool> composite(bound / 2 + 1);
    for (std::uint32_t p = 3; u64(p) * p <= bound; p += 2) {
        if (!composite[p / 2]) {
            for (u64 m = u64(p) * p; m <= bound; m += 2 * p) composite[m / 2] = true;
        }
    }
    std::vector<u64> residual(hi - lo + 1);
    std::iota(residual.begin(), residual.end(), lo);
    std::vector<unsigned char> omega(residual.size());
    auto divide = [&](std::uint32_t p) {
        for (u64 i = (p - lo % p) % p; i < residual.size(); i += p) {
            do {
                residual[i] /= p;
                ++omega[i];
            } while (residual[i] % p == 0);
        }
    };
    divide(2);
    for (std::uint32_t p = 3; p <= bound; p += 2) {
        if (!composite[p / 2]) divide(p);
    }
    for (std::size_t i = 0; i < residual.size(); ++i) omega[i] += residual[i] > 1;
    return omega;
}

int main() {
    constexpr u64 start = 100218289739447266ULL;
    constexpr u64 end = start + 1049999;
    constexpr int right_limit = 2000000;
    const auto small = segment_omega(2, right_limit + 8);
    const auto left = segment_omega(start - right_limit, end + 2);
    std::vector<int> rights;
    for (int q = 5; q <= right_limit; q += 6) {
        if (small[q-2] == 1 && small[q+4] == 1 && small[q] <= 2 && small[q+6] <= 2) {
            rights.push_back(q);
        }
    }
    std::size_t targets = 0, missed_old = 0, missed_all = 0, hard_old = 0;
    int maximum_first = 0;
    u64 extremum_target = 0;
    for (u64 n = start; n <= end; n += 6) {
        ++targets;
        int first = 0;
        for (int q : rights) {
            const auto i = n - q - (start - right_limit);
            if (left[i] == 1 && left[i+2] <= 2) {
                first = q;
                break;
            }
        }
        if (n == start && first != 554627) return 1;
        if (!first) ++missed_all;
        if (!first || first > 513047) {
            ++missed_old;
            if (n % 1050 == 16) ++hard_old;
        }
        if (first > maximum_first) {
            maximum_first = first;
            extremum_target = n;
        }
    }
    std::cout << "targets=" << targets << " rights=" << rights.size()
              << " old_misses=" << missed_old << " hard_old_misses=" << hard_old
              << " no_right_to_limit=" << missed_all << '\n'
              << "maximum_found_first=" << maximum_first << " target=" << extremum_target << '\n';
    return targets == 175000 ? 0 : 1;
}
