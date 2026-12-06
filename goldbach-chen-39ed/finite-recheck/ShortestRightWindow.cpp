// Exact shortest common subintervals of a fixed physical domain for true Chen representations.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using std::array;
using std::vector;

struct Domain {
    int nlo, nhi, qlo, qhi;
    int count() const { return (nhi - nlo) / 6 + 1; }
    int max_value() const { return std::max(nhi - qlo + 2, qhi + 8); }
};

struct Banks {
    vector<int> right, left;
};

template<class Chen> Banks collect(const Domain& d, Chen is_chen) {
    Banks bank;
    for (int q = d.qlo; q <= d.qhi; q += 6)
        if (is_chen(q) && is_chen(q + 6)) bank.right.push_back(q);
    for (int p = d.nlo - d.qhi; p <= d.nhi - d.qlo; p += 6)
        if (is_chen(p)) bank.left.push_back(p);
    return bank;
}

Banks by_first_factor(const Domain& d) {
    int limit = d.max_value();
    vector<uint16_t> factor(limit / 2 + 1);
    for (int p = 3; p <= limit / p; p += 2) {
        if (factor[p / 2]) continue;
        for (int t = p * p; t <= limit; t += 2 * p)
            if (!factor[t / 2]) factor[t / 2] = static_cast<uint16_t>(p);
    }
    return collect(d, [&](int p) {
        int f = factor[(p + 2) / 2];
        return !factor[p / 2] && (!f || !factor[((p + 2) / f) / 2]);
    });
}

Banks by_prime_products(const Domain& d) {
    int limit = d.max_value();
    vector<uint8_t> prime(limit / 2 + 1, 1), semiprime(limit / 2 + 1);
    prime[0] = 0;
    for (int p = 3; p <= limit / p; p += 2)
        if (prime[p / 2])
            for (int t = p * p; t <= limit; t += 2 * p) prime[t / 2] = 0;
    vector<int> primes;
    for (int p = 3; p <= limit; p += 2) if (prime[p / 2]) primes.push_back(p);
    for (size_t i = 0; i < primes.size() && primes[i] <= limit / primes[i]; ++i) {
        int p = primes[i];
        auto last = std::upper_bound(primes.begin() + i, primes.end(), limit / p);
        for (auto it = primes.begin() + i; it < last; ++it) semiprime[(p * *it) / 2] = 1;
    }
    return collect(d, [&](int p) { return prime[p / 2] && (prime[(p + 2) / 2] || semiprime[(p + 2) / 2]); });
}

template<class Visitor> int visit(const Domain& d, const Banks& b, int q, Visitor fn) {
    auto first = std::lower_bound(b.left.begin(), b.left.end(), d.nlo - q);
    auto last = std::upper_bound(first, b.left.end(), d.nhi - q);
    for (auto it = first; it != last; ++it) fn((*it + q - d.nlo) / 6);
    return static_cast<int>(last - first);
}

constexpr array<int, 4> threshold{1, 2, 3, 5};

struct Best {
    int span = std::numeric_limits<int>::max();
    vector<std::pair<int, int>> ties;
    void record(int width, int i, int j) {
        if (width < span) { span = width; ties.clear(); }
        if (width == span) ties.emplace_back(i, j);
    }
};

array<Best, 4> optimize(const Domain& d, const Banks& b, std::ostream& log) {
    if (b.right.size() >= std::numeric_limits<uint16_t>::max()) throw std::runtime_error("too many right ranks");
    vector<array<uint16_t, 5>> history(d.count());
    array<vector<int>, 4> hist;
    array<int, 4> leftmost{};
    array<Best, 4> best;
    for (auto& a : hist) { a.resize(b.right.size() + 1); a[0] = d.count(); }
    uint64_t sum = 0;
    for (size_t j = 0; j < b.right.size(); ++j) {
        uint16_t rank = static_cast<uint16_t>(j + 1);
        int q = b.right[j];
        int hits = visit(d, b, q, [&](int n) {
            auto& old = history[n];
            --hist[0][old[0]];
            --hist[1][old[1]]; ++hist[1][old[0]];
            --hist[2][old[2]]; ++hist[2][old[1]];
            --hist[3][old[4]]; ++hist[3][old[3]];
            old = {rank, old[0], old[1], old[2], old[3]};
        });
        hist[0][rank] = hits;
        sum += hits;
        for (size_t k = 0; k < threshold.size(); ++k) {
            int& first = leftmost[k];
            while (hist[k][first] == 0) ++first;
            if (first) best[k].record(q - b.right[first - 1], first - 1, static_cast<int>(j));
        }
    }
    log << "domain\t" << d.nlo << '\t' << d.nhi << '\t' << d.count() << '\t'
        << d.qlo << '\t' << d.qhi << '\t' << b.right.size() << '\t' << b.left.size()
        << "\ttrue_pairs\t" << sum << '\n';
    return best;
}

void certify_shorter(const Domain& d, const Banks& b, int k, int span, std::ostream& cert) {
    vector<uint16_t> count(d.count());
    vector<uint64_t> bad((d.count() + 63) / 64, ~uint64_t{0});
    if (d.count() % 64) bad.back() = (uint64_t{1} << (d.count() % 64)) - 1;
    int right = static_cast<int>(b.right.size()) - 1;
    for (int left = right; left >= 0; --left) {
        int q = b.right[left];
        while (b.right[right] - q >= span) {
            visit(d, b, b.right[right--], [&](int u) {
                if (count[u]-- == k) bad[u / 64] |= uint64_t{1} << (u % 64);
            });
        }
        visit(d, b, q, [&](int u) {
            if (++count[u] == k) bad[u / 64] &= ~(uint64_t{1} << (u % 64));
        });
        auto it = std::find_if(bad.begin(), bad.end(), [](uint64_t v) { return v != 0; });
        if (it == bad.end()) throw std::runtime_error("a shorter window covers all targets");
        int point = static_cast<int>((it - bad.begin()) * 64 + std::countr_zero(*it));
        if (count[point] >= k) throw std::runtime_error("inconsistent uncovered target");
        cert << k << '\t' << q << '\t' << b.right[right] << '\t' << d.nlo + 6 * point << '\t' << count[point] << '\n';
    }
}

void verify_optimum(const Domain& d, const Banks& b, int k, const Best& best, std::ostream& log) {
    if (best.ties.empty() || best.span <= 0) throw std::runtime_error("no nontrivial covering interval");
    for (auto [first, last] : best.ties) {
        vector<uint16_t> count(d.count());
        for (int j = first; j <= last; ++j)
            visit(d, b, b.right[j], [&](int u) { ++count[u]; });
        auto extreme = std::min_element(count.begin(), count.end());
        if (*extreme != k) throw std::runtime_error("incorrect minimum in optimal window");
        int n = d.nlo + 6 * static_cast<int>(extreme - count.begin());
        log << "optimum\t" << k << '\t' << best.span << '\t' << best.span + 1 << '\t'
            << b.right[first] << '\t' << b.right[last] << '\t' << last - first + 1 << '\t'
            << std::count(count.begin(), count.end(), k) << '\t' << n << "\tright_at_first";
        for (int j = first; j <= last; ++j)
            if (std::binary_search(b.left.begin(), b.left.end(), n - b.right[j])) log << '\t' << b.right[j];
        log << '\n';
        log << "extremes\t" << k;
        for (int u = 0; u < d.count(); ++u) if (count[u] == k) log << '\t' << d.nlo + 6 * u;
        log << '\n';
    }
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::runtime_error("usage: ShortestRightWindow 18m|100m");
    std::string name = argv[1];
    Domain d{};
    if (name == "18m") d = {27000004, 37199998, 6200003, 11999999};
    else if (name == "100m") d = {150000004, 202000000, 84166667, 87499991};
    else throw std::runtime_error("unknown domain");
    if (d.nlo % 6 != 4 || d.nhi % 6 != 4 || d.qlo % 6 != 5 || d.qhi % 6 != 5)
        throw std::runtime_error("wrong endpoint residues");
    std::ofstream report("shortest-" + name + ".tsv"), cert("shorter-blockers-" + name + ".tsv");
    if (!report || !cert) throw std::runtime_error("could not open output file");
    Banks forward = by_first_factor(d);
    auto best = optimize(d, forward, report);
    report.flush();
    Banks backward = by_prime_products(d);
    if (forward.right != backward.right || forward.left != backward.left) throw std::runtime_error("independent banks differ");
    cert << "k\tq_first\tq_last\tdeficient_n\tcount\n";
    for (size_t i = 0; i < threshold.size(); ++i) {
        verify_optimum(d, backward, threshold[i], best[i], report);
        certify_shorter(d, backward, threshold[i], best[i].span, cert);
        report.flush();
        std::cout << name << " k=" << threshold[i] << " verified span=" << best[i].span
                  << " ties=" << best[i].ties.size() << std::endl;
    }
    if (!report || !cert) throw std::runtime_error("output write failure");
}
