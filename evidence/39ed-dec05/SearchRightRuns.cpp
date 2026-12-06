// Search a single forced-five branch for complete true right runs, step 1050.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <intrin.h>

using u64 = unsigned __int64;
constexpr int width = 4;

u64 mod_product(u64 a, u64 b, u64 n) {
    u64 high, remainder;
    const u64 low = _umul128(a, b, &high);
    _udiv128(high, low, n, &remainder);
    return remainder;
}

bool prime(u64 n) {
    if (n < 2 || !(n & 1)) return n == 2;
    u64 odd = n - 1;
    int shifts = 0;
    while (!(odd & 1)) { odd >>= 1; ++shifts; }
    for (u64 a : {2ull, 325ull, 9375ull, 28178ull, 450775ull, 9780504ull, 1795265022ull}) {
        if (a % n == 0) continue;
        u64 x = 1, y = a % n;
        for (u64 d = odd; d; d >>= 1) {
            if (d & 1) x = mod_product(x, y, n);
            y = mod_product(y, y, n);
        }
        if (x == 1 || x == n - 1) continue;
        bool reaches_minus = false;
        for (int j = 1; j < shifts; ++j) {
            x = mod_product(x, x, n);
            if (x == n - 1) { reaches_minus = true; break; }
        }
        if (!reaches_minus) return false;
    }
    return true;  // Every reported endpoint is independently factored before use.
}

bool allowed(int u, int p) {
    for (int i = 0; i < width; ++i) {
        const int v = u + 210*i;
        if (v % p == 0 || (5*v - 8) % p == 0 || (5*v - 2) % p == 0) return false;
    }
    return true;
}

std::vector<int> primes_to(int n) {
    std::vector<bool> composite(n+1);
    std::vector<int> primes;
    for (int p = 2; p <= n; ++p) {
        if (composite[p]) continue;
        primes.push_back(p);
        if (p <= n/p) for (int j = p*p; j <= n; j += p) composite[j] = true;
    }
    return primes;
}

bool two_factors(u64 n, const std::vector<int>& primes) {
    if (prime(n)) return true;
    for (u64 p : primes) {
        if (p > n/p) return true;
        if (n % p == 0) return prime(n/p);
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc < 3 || argc > 4) return 2;
    const u64 start = std::strtoull(argv[1], nullptr, 10);
    const u64 end = std::strtoull(argv[2], nullptr, 10);
    const int requested7 = argc == 4 ? std::atoi(argv[3]) : -1;
    if (start < 10000 || end <= start || end > 3000000000000000ull) return 2;
    if (requested7 < -1 || requested7 > 6) return 2;
    int root = 1;
    while (u64(root)*root < 5*(end + 210*width)) ++root;
    const auto primes = primes_to(root);
    u64 wheel = 1;
    std::vector<int> residues{0};
    for (int p : {2,3,5,7,11,13,17,19}) {
        std::vector<int> next;
        for (int a : residues) for (int i = 0; i < p; ++i) {
            const int x = static_cast<int>(a + i*wheel);
            if (allowed(x % p, p) &&
                (p != 7 || requested7 < 0 || ((5*(x%7) + 6)%7 == requested7))) next.push_back(x);
        }
        wheel *= p;
        residues.swap(next);
    }
    std::vector<int> small;
    std::vector<std::vector<unsigned char>> tables;
    for (int p : primes) {
        if (p < 23) continue;
        if (p > 251) break;
        small.push_back(p);
        tables.emplace_back(p);
        for (int j = 0; j < p; ++j) tables.back()[j] = allowed(j,p);
    }
    u64 number = 0, prime_tuples = 0;
    for (u64 block = start/wheel*wheel; block < end; block += wheel) {
        for (int a : residues) {
            u64 u = block+a;
            if (u < start || u >= end) continue;
            bool ok = true;
            for (size_t j=0; j<small.size(); ++j)
                if (!tables[j][u%small[j]]) { ok=false; break; }
            if (!ok) continue;
            ++number;
            for (int i=0; i<width; ++i) {
                u64 v = u+210*i;
                if (!prime(v) || !prime(5*v-8) || !prime(5*v-2)) { ok=false; break; }
            }
            if (!ok) continue;
            ++prime_tuples;
            for (int i=0; i<width; ++i) {
                if (!two_factors(5*(u+210*i)-6, primes)) { ok=false; break; }
            }
            if (ok) std::cout << "true run " << 5*u-8 << " residue7 " << (5*u-8)%7 << std::endl;
        }
    }
    std::cout << "tested u in [" << start << "," << end << "), after wheel " << number
              << ", twelve primes " << prime_tuples << std::endl;
}
