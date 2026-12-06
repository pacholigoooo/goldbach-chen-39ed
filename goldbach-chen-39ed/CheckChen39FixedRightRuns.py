"""Check fixed right endpoints for consecutive targets in each row modulo 1050."""

from math import gcd, isqrt


def factors(value):
    result = []
    for divisor in range(2, isqrt(value) + 1):
        if divisor * divisor > value:
            break
        while value % divisor == 0:
            result.append(divisor)
            value //= divisor
    if value > 1:
        result.append(value)
    return result


def chen(value):
    return factors(value) == [value] and len(factors(value + 2)) <= 2


def compatible(row, right):
    return gcd(row - right, 1050) == gcd(row - right + 2, 1050) == 1


def main():
    runs = {233: 3, 857: 3, 13901: 3, 1507847987: 3, 311: 4, 174377051: 4,
            28_840_168_952_207: 4, 270_950_296_807_907: 4}
    for first, length in runs.items():
        for index in range(length):
            right = first + 1050 * index
            assert chen(right) and chen(right + 6), right

    rows = range(4, 1050, 6)
    assert all(any(compatible(row, first) for first in runs) for row in rows)
    four = [first for first, length in runs.items() if length == 4]
    assert all(any(compatible(row, first) for first in four) for row in rows)
    assert compatible(16, 857)
    print("All 175 rows have four consecutive targets with one common Chen left endpoint.")


if __name__ == "__main__":
    main()
