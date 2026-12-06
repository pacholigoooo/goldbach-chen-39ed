"""Exact signed average of the degree-five and six kernels at a positive rough cutoff."""

from fractions import Fraction as F
from math import factorial


def volume(size, cutoff):
    if size == 1:
        return F(1)
    return max(0, 1 - size * cutoff) ** (size - 1) / F(factorial(size - 1))


def square_mean(size, cutoff):
    return F(1, size) + F(size - 1, size * (size + 1)) * (1 - size * cutoff) ** 2


def model_debits(cutoff):
    debits = {3: F(5, 3) * (1 - 2 * cutoff) ** 3}
    for rank in [4, 5, 6]:
        total = F(0)
        for i in range(1, rank):
            j = rank - i
            weight = volume(i, cutoff) * volume(j, cutoff) / (factorial(i) * factorial(j))
            if rank == 4:
                coefficient = 60 * (square_mean(i, cutoff) + square_mean(j, cutoff) - 1)
            else:
                coefficient = 240 if rank == 5 else 1440
            total += coefficient * weight
        debits[rank] = total
    return debits


def average(cutoff):
    return 1 - sum(model_debits(cutoff).values())


if __name__ == "__main__":
    assert average(F(0)) == -55
    left, right = F("0.263916608"), F("0.263916609")
    assert average(left) < 0 < average(right)
    for value in ["0", ".0065", ".1685", ".234", ".27", "0.263916608", "0.263916609"]:
        x = F(value)
        print(value, f"{float(average(x)):.12f}")
