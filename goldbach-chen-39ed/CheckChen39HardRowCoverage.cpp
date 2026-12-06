#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using U64 = std::uint64_t;
constexpr U64 wheel = 1050, target_row = 16, right_row = 647;
constexpr unsigned prime_failure = 128;

U64 first_after(U64 lower, U64 residue) {
    U64 start = lower + 1;
    return start + (residue + wheel - start % wheel) % wheel;
}

U64 sqrt_floor(U64 n) {
    U64 s = static_cast<U64>(std::sqrt(static_cast<long double>(n)));
    while ((s + 1) <= n / (s + 1)) ++s;
    while (s > n / s) --s;
    return s;
}

U64 mod_power(U64 a, U64 k, U64 p) {
    U64 result = 1;
    while (k) {
        if (k & 1) result = result * a % p;
        a = a * a % p;
        k >>= 1;
    }
    return result;
}

struct Prime { U64 p, inv; };

std::vector<Prime> primes_for(U64 maximum) {
    U64 bound = sqrt_floor(maximum);
    std::vector<bool> composite(bound + 1, false);
    std::vector<Prime> result;
    for (U64 p = 2; p <= bound; ++p) {
        if (composite[p]) continue;
        for (U64 t = p * p; t <= bound; t += p) composite[t] = true;
        if (wheel % p) result.push_back({p,mod_power(wheel % p, p - 2, p)});
    }
    return result;
}

U64 root(U64 a, const Prime& prime) {
    return ((prime.p - a % prime.p) % prime.p) * prime.inv % prime.p;
}

struct Strike { U64 step, next; };

struct Sieve {
    std::vector<Strike> composite, factors;

    void prime_form(U64 first, U64 maximum, const std::vector<Prime>& primes) {
        if (std::gcd(first, wheel) != 1 || first <= sqrt_floor(maximum))
            throw std::runtime_error("Prime progression must avoid the wheel and exceed its sieve primes");
        for (const auto& s : primes) {
            if (s.p * s.p > maximum) break;
            composite.push_back({s.p, root(first, s)});
        }
    }

    void companion(U64 first, U64 maximum, const std::vector<Prime>& primes) {
        if (std::gcd(first, wheel) != 1)
            throw std::runtime_error("The free companion must avoid the wheel");
        for (const auto& s : primes) {
            U64 p = s.p;
            if (p * p > maximum) break;
            U64 i = root(first, s);
            factors.push_back({p, i});
            U64 quotient = (first + wheel * i) / p;
            U64 lift = ((p - quotient % p) % p) * s.inv % p;
            factors.push_back({p * p, i + p * lift});
        }
    }

    void apply(std::vector<std::uint8_t>& flags, U64 begin, U64 end) {
        for (auto& s : composite) {
            U64 i = s.next;
            for (; i < end; i += s.step) flags[i - begin] |= prime_failure;
            s.next = i;
        }
        for (auto& s : factors) {
            U64 i = s.next;
            for (; i < end; i += s.step) ++flags[i - begin];
            s.next = i;
        }
    }
};

std::vector<U64> select_rights(U64 x, size_t wanted, const std::vector<Prime>& primes) {
    U64 first = first_after(5 * x / 6, right_row);
    U64 last = 7 * x / 8 - 6;
    U64 entries = (last - first) / wheel + 1;
    Sieve sieve;
    sieve.prime_form(first, last, primes);
    sieve.prime_form(first + 6, last + 6, primes);
    // For p outside the wheel, (q+8)/5 and q+8 have the same vanishing index.
    if ((first + 8) % 5 || std::gcd((first + 8) / 5, wheel) != 1)
        throw std::runtime_error("Forced prime quotient has a wheel divisor");
    for (const auto& s : primes) {
        if (s.p * s.p > (last + 8) / 5) break;
        sieve.composite.push_back({s.p, root(first + 8, s)});
    }
    sieve.companion(first + 2, last + 2, primes);
    std::vector<U64> rights;
    for (U64 begin = 0; begin < entries && rights.size() < wanted;) {
        U64 end = std::min(entries, begin + (1ULL << 19));
        std::vector<std::uint8_t> flags(end - begin);
        sieve.apply(flags, begin, end);
        for (U64 i = begin; i < end && rights.size() < wanted; ++i)
            if (flags[i - begin] <= 1) rights.push_back(first + wheel * i);
        begin = end;
    }
    if (rights.empty()) throw std::runtime_error("No genuine right point in the selected window");
    return rights;
}

std::vector<U64> left_mask(U64 first, U64 entries, const std::vector<Prime>& primes, U64& admissible) {
    U64 last = first + wheel * (entries - 1);
    Sieve sieve;
    sieve.prime_form(first, last, primes);
    sieve.companion(first + 2, last + 2, primes);
    std::vector<U64> mask((entries + 63) / 64 + 2);
    constexpr U64 block = 1ULL << 20;
    for (U64 begin = 0; begin < entries; begin += block) {
        U64 end = std::min(entries, begin + block);
        std::vector<std::uint8_t> flags(end - begin);
        sieve.apply(flags, begin, end);
        for (U64 i = 0; i < flags.size(); ++i)
            if (flags[i] <= 1) mask[(begin + i) >> 6] |= U64{1} << (i & 63);
    }
    admissible = 0;
    for (U64 word : mask) admissible += std::popcount(word);
    return mask;
}

struct Offset { U64 word; unsigned bit; };

U64 shifted_word(const std::vector<U64>& mask, U64 word, const Offset& offset) {
    const U64* pair = mask.data() + word + offset.word;
    if (!offset.bit) return pair[0];
    return (pair[0] >> offset.bit) | (pair[1] << (64 - offset.bit));
}

void certify(U64 x, unsigned bits, size_t wanted) {
    if (x < 1000000 || x > 4000000000000ULL || bits == 0 || bits > 8 || wanted == 0)
        throw std::runtime_error("Scale, saturation bits, or right-point limit outside the supported range");
    U64 n0 = first_after(x + x / 2, target_row);
    U64 nmax = 2 * x - ((2 * x + wheel - target_row) % wheel);
    U64 targets = (nmax - n0) / wheel + 1;
    auto primes = primes_for(2 * x + 8);
    auto rights = select_rights(x, wanted, primes);
    U64 p0 = n0 - rights.back(), maximum_p = nmax - rights.front(), admissible;
    U64 entries = (maximum_p - p0) / wheel + 1;
    std::cout << "X=" << x << " n0=" << n0 << " nmax=" << nmax << " targets=" << targets
              << " rights=" << rights.size() << " q_first=" << rights.front()
              << " q_last=" << rights.back() << std::endl;
    auto mask = left_mask(p0, entries, primes, admissible);
    std::cout << "p0=" << p0 << " pmax=" << maximum_p << " left_entries=" << entries
              << " certified_left=" << admissible << std::endl;
    std::vector<Offset> offsets;
    for (U64 q : rights) {
        U64 pos = (rights.back() - q) / wheel;
        offsets.push_back({pos >> 6, static_cast<unsigned>(pos & 63)});
    }
    unsigned threshold = 1u << bits;
    U64 failures = 0, first_failure = 0, sum_iterations = 0;
    size_t max_iterations = 0;
    for (U64 word = 0; word < (targets + 63) / 64; ++word) {
        unsigned live = static_cast<unsigned>(std::min<U64>(64, targets - word * 64));
        U64 valid = live == 64 ? ~U64{0} : ((U64{1} << live) - 1);
        std::array<U64, 8> counters{};
        U64 done = ~valid;
        size_t used = 0;
        for (const auto& offset : offsets) {
            U64 carry = shifted_word(mask, word, offset) & ~done;
            for (unsigned i = 0; i < bits && carry; ++i) {
                U64 next = counters[i] & carry;
                counters[i] ^= carry;
                carry = next;
            }
            done |= carry;
            ++used;
            if (done == ~U64{0}) break;
        }
        U64 missing = ~done & valid;
        if (missing) {
            if (!failures) first_failure = n0 + wheel * (64 * word + std::countr_zero(missing));
            failures += std::popcount(missing);
        }
        max_iterations = std::max(max_iterations, used);
        sum_iterations += used;
    }
    std::cout << "certified_threshold=" << threshold << " below_threshold=" << failures
              << " first_below=" << first_failure << " max_rights_tested=" << max_iterations
              << " word_iterations=" << sum_iterations << std::endl;
}

int main(int argc, char** argv) {
    if (argc != 4) {
        std::cerr << "usage: CheckChen39HardRowCoverage X saturation_bits maximum_rights\n";
        return 2;
    }
    certify(std::stoull(argv[1]), static_cast<unsigned>(std::stoul(argv[2])),
            static_cast<size_t>(std::stoull(argv[3])));
}
