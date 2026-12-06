"""Independently count actual one-center marginals at the four threshold rows."""
import numpy as np


def check_window(q0, q1, tests):
    bound = max(n - q0 + 2 for n, _ in tests)
    prime = np.ones(bound + 1, dtype=bool)
    prime[:2] = False
    for t in range(2, int(bound**0.5) + 1):
        if prime[t]:
            prime[t * t :: t] = False
    primes = np.flatnonzero(prime)
    p2 = prime.copy()
    for t in primes:
        if t * t > bound:
            break
        lo, hi = np.searchsorted(primes, [t, bound // t + 1])
        p2[t * primes[lo:hi]] = True
    q = np.arange(q0, q1 + 1, 6)
    right = p2[q + 2] & p2[q + 8]
    for n, z in tests:
        rough = np.ones(q1 + 7, dtype=bool)
        for t in primes[:np.searchsorted(primes, z + 1)]:
            rough[t::t] = False
        p = n - q
        b = right & prime[p] & p2[p + 2] & rough[q] & rough[q + 6]
        size, first, second = (np.count_nonzero(mask) for mask in
                               (b, b & prime[q], b & prime[q + 6]))
        both = np.count_nonzero(b & prime[q] & prime[q + 6])
        neither = np.count_nonzero(b & ~prime[q] & ~prime[q + 6])
        assert first + second - size == both - neither
        print(n, z, size, first, second, both, neither, both - neither, sep="\t")


print("n", "Z", "base", "first_prime", "second_prime", "both_prime",
      "both_composite", "marginal_lower", sep="\t")
check_window(1040003, 1999997, [(4982806, 192), (4982806, 193),
                                (5414866, 136), (5414866, 137)])
check_window(6200003, 11999999, [(36662446, 172), (36662446, 173),
                                 (32882866, 156), (32882866, 157),
                                 (28099066, 157)])
