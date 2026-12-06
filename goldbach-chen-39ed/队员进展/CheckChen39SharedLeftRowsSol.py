from math import gcd, isqrt


WHEEL = 1050
RIGHT_WITNESSES = (
    5, 11, 17, 23, 41, 47, 53, 83, 101, 107, 131, 1187,
    21143, 191, 5471, 227, 233, 251, 257, 263, 67493, 311, 2441, 347,
    353, 5651, 1481, 4637, 443, 461, 503, 3671, 6827, 1601, 557, 563,
    3761, 641, 647, 653, 6971, 677, 10133, 34313, 4931, 2837, 22811, 821,
    1901, 857, 2963, 881, 35537, 14543, 941, 947, 971, 977, 3083, 2081,
)
LEFT_CLASSES = (29, 209, 521, 989, 401, 167, 41)


def is_prime(value):
    return value >= 2 and all(value % divisor for divisor in range(2, isqrt(value) + 1))


def factor_count(value):
    count = 0
    divisor = 2
    while divisor * divisor <= value:
        while value % divisor == 0:
            count += 1
            value //= divisor
        divisor += 1
    return count + (value > 1)


def possible_right_classes():
    classes = {5, 17, 23}
    for residue in range(5, WHEEL, 6):
        modulo_five = residue % 5
        modulo_seven = residue % 7
        if modulo_seven not in (2, 3, 4, 5, 6):
            continue
        if modulo_five == 1:
            classes.add(residue)
        if modulo_five == 2 and modulo_seven != 6 and residue % 25 != 17:
            classes.add(residue)
        if modulo_five == 3 and modulo_seven != 5 and residue % 25 != 23:
            classes.add(residue)
    return classes


def main():
    classes = {q % WHEEL for q in RIGHT_WITNESSES}
    assert len(RIGHT_WITNESSES) == len(classes) == 60
    assert classes == possible_right_classes()
    assert max(RIGHT_WITNESSES) == 67493
    for q in RIGHT_WITNESSES:
        for center in (q, q + 6):
            assert is_prime(center)
            assert factor_count(center + 2) <= 2

    for left in LEFT_CLASSES:
        assert left % 6 == 5 and gcd(left * (left + 2), WHEEL) == 1
    target_classes = {(left + q) % WHEEL for left in LEFT_CLASSES for q in classes}
    assert target_classes == set(range(4, WHEEL, 6))
    print("Verified 60 actual right classes, a maximum right witness of 67493, and all 175 target classes.")


if __name__ == "__main__":
    main()
