"""Certify a positive score for two true centers with P20 companions."""

from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction
from math import lcm


def insert_exponent(signature, exponent):
    if exponent == 0:
        return signature
    pos = bisect_left(signature, exponent)
    return signature[:pos] + bytes([exponent]) + signature[pos:]


def exponent_groups(signature):
    start = 0
    while start < len(signature):
        end = start + 1
        while end < len(signature) and signature[end] == signature[start]:
            end += 1
        yield start, end
        start = end


def krylov_moments(size, depth, penalty):
    # The degree determines the omitted slack exponent. Each orbit entry
    # is the sum of the coefficients of all its divided-power monomials.
    states = {b"": 1}
    scale = 1
    moments = []
    for degree in range(depth + 1):
        moments.append(Fraction(sum(states.values()), scale))
        if degree == depth:
            break

        contracted = defaultdict(int)
        for signature, weight in states.items():
            contracted[signature] += (size - len(signature)) * weight
            for start, end in exponent_groups(signature):
                rest = signature[:start] + signature[start + 1 :]
                contracted[rest] += (end - start) * weight

        common = lcm(*range(1, degree + 2))
        next_states = defaultdict(int)
        projected = defaultdict(int)
        for rest, weight in contracted.items():
            combined = degree - sum(rest)
            integral_weight = weight * penalty.denominator * common
            projection_weight = -weight * penalty.numerator * (common // (combined + 1))
            for exponent in range(combined + 1):
                signature = insert_exponent(rest, exponent)
                next_states[signature] += integral_weight
                projected[signature] += projection_weight
            next_states[insert_exponent(rest, combined + 1)] += integral_weight

        # P preserves the degree. Multiplication by t_0+...+t_k=1 puts it
        # at the same degree as T, preserving the function on the simplex.
        for signature, weight in projected.items():
            next_states[signature] += (degree - sum(signature) + 1) * weight
            if len(signature) < size:
                next_states[b"\x01" + signature] += (size - len(signature)) * weight
            for start, end in exponent_groups(signature):
                exponent = signature[start]
                raised = signature[: end - 1] + bytes([exponent + 1]) + signature[end:]
                next_states[raised] += (exponent + 1) * (end - start) * weight

        scale *= penalty.denominator * common * (size + degree + 1)
        states = next_states

    assert moments[0] == 1
    if depth:
        assert moments[1] == Fraction(2 * size, size + 1) - size * penalty
    return moments


def first_positive_dimension(moments, dimension, threshold):
    matrix = [
        [moments[i + j + 1] - threshold * moments[i + j] for j in range(dimension)]
        for i in range(dimension)
    ]
    for j in range(dimension):
        pivot = matrix[j][j]
        if pivot > 0:
            return j + 1
        assert pivot < 0
        for i in range(j + 1, dimension):
            multiplier = matrix[i][j] / pivot
            for column in range(i, dimension):
                matrix[i][column] -= multiplier * matrix[j][column]
                matrix[column][i] = matrix[i][column]
    return 0


def main():
    size, exponent, companion_rank, dimension = 135, 6, 20, 19
    radius, width = Fraction(".2499999"), Fraction(".07")
    center = 1 - width
    energy = Fraction(exponent * (size + 2 * exponent), 2 * (2 * exponent - 1))
    second_moment = Fraction(exponent, 2 * exponent - 1)
    companion_cost = energy / (radius * width) + 2 - second_moment
    penalty = companion_cost / (2 ** (companion_rank + 1) * radius * center)
    moments = krylov_moments(size, 2 * dimension - 1, penalty)
    pivot = first_positive_dimension(moments, dimension, 1 / (radius * center))
    assert pivot == 19
    print(f"k={size}, companion rank<={companion_rank}, first positive dimension={pivot}")


if __name__ == "__main__":
    main()
