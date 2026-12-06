"""Find or verify all two-place words using the entire indicated right prefix."""

from functools import cache
from itertools import product
from math import isqrt

from CheckChen39RightEnergy import factors, primes_up_to


def find_words(scale=40_000_000, step_parameter=1049, right_limit=647):
    wheel = 1050
    letters = (0, 17, 47, 647)
    primes = primes_up_to(isqrt(2 * scale + 8))

    @cache
    def chen(n):
        return n >= 2 and len(factors(n, primes)) == 1 and len(factors(n + 2, primes)) <= 2

    @cache
    def strong_chen(n):
        return chen(n) and min(factors(n + 2, primes)) ** 10 >= n

    rights = [q for q in range(2, right_limit + 1) if chen(q) and chen(q + 6)]

    @cache
    def letter(n):
        hits = [q for q in rights if chen(n - q)]
        if not hits:
            return 0
        if len(hits) == 1 and hits[0] in letters and strong_chen(n - hits[0]):
            return hits[0]
        return None

    assert strong_chen(step_parameter)
    lo = scale + scale // 2 + 1
    first = lo + (16 - lo) % wheel
    shift = wheel * step_parameter
    expected = set(product(letters, repeat=2))
    starts = {}
    for n in range(first, 2 * scale - shift + 1, wheel):
        word = (letter(n), letter(n + shift))
        if word in expected and word not in starts:
            starts[word] = n
            if starts.keys() == expected:
                break
    if starts.keys() != expected:
        raise ValueError(f"Missing words {sorted(expected - starts.keys())}")
    return rights, [[starts[(a, b)] for b in letters] for a in letters]


if __name__ == "__main__":
    right_pool, table = find_words()
    print(f"Verified {len(right_pool)} true right endpoints in [1,647].")
    for row in table:
        print(*row)
