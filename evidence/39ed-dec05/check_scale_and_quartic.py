"""Check the integer endpoints and the near-square test on a finite prefix."""
from array import array
from math import isqrt


def right_window(scale, target):
    return scale + scale // 2 < target <= 2 * scale


def test_scales():
    scale_tests = 0
    for k in range(2000):
        target = 6 * k + 4
        low, high = 3 * k + 2, 4 * k + 2
        for scale in (low - 1, low, high, high + 1):
            assert right_window(scale, target) == (low <= scale <= high)
            scale_tests += 1
        assert high - low + 1 == k + 1
    for scale in range(40, 4040):
        first = (5 * scale + 7) // 8
        second = (3 * scale + 3) // 4
        assert first + first // 2 < scale and second + second // 2 <= 2 * first
        assert scale + scale // 2 <= 2 * second
    for k in range(95):
        target = 6 * k + 4
        for q in range(target + 1):
            low = max(3 * k + 2, (8 * q + 6) // 7)
            high = min(4 * k + 2, (6 * q - 1) // 5)
            for scale in (low - 1, low, high, high + 1):
                exact = right_window(scale, target) and 5 * scale < 6 * q and 8 * q <= 7 * scale
                assert exact == (low <= scale <= high)
    return scale_tests


def ceil_sqrt(m):
    return 1 + isqrt(m - 1)


def test_presieve(limit):
    first_factor = array("I", [0]) * (limit + 7)
    for prime in range(2, isqrt(limit + 6) + 1):
        if not first_factor[prime]:
            for m in range(prime * prime, limit + 7, prime):
                if not first_factor[m]:
                    first_factor[m] = prime

    def passes(m):
        root = isqrt(m)
        return first_factor[m] == 0 or first_factor[m] > root - isqrt(root)

    singles = squares = double_pass = qualified_positions = qualified_prime_triples = 0
    for m in range(65537, limit + 1, 2):
        if passes(m):
            excess = ceil_sqrt(m) ** 2 - m
            composite = first_factor[m] != 0
            assert composite == (isqrt(excess) ** 2 == excess)
            if composite:
                singles += 1
                squares += (excess == 0)
            if m % 3 == 2 and ceil_sqrt(m) % 3:
                assert not composite
            if passes(m + 6):
                double_pass += 1
                assert not (composite and first_factor[m + 6])
        if m % 30 not in (17, 23):
            continue
        quotient = (m + (8 if m % 30 == 17 else 2)) // 5
        if quotient < 65536:
            continue
        axes = (m, m + 6, quotient)
        if all(ceil_sqrt(axis) % 3 for axis in axes):
            qualified_positions += 1
            real = all(not first_factor[axis] for axis in axes)
            assert all(passes(axis) for axis in axes) == real
            qualified_prime_triples += real
    return {"single_false_positives": singles, "prime_squares_included": squares,
            "two_centers_pass": double_pass, "both_centers_false": 0,
            "mod3_qualified_positions": qualified_positions,
            "mod3_genuine_prime_triples": qualified_prime_triples}


if __name__ == "__main__":
    print("integer window boundary checks", test_scales())
    print("odd integers through 2000000", test_presieve(2000000))

