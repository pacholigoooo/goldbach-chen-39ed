"""Enumerate the sharp lower affine bounds for UM(A or B), exactly."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import gcd, isqrt, lcm
import sys


PAIRS = list(combinations(range(4), 2))
STATES = list(product((0, 1), repeat=4))
ROWS = [[1, *bits, *(bits[i] * bits[j] for i, j in PAIRS)] for bits in STATES]
TARGET = [u * m * max(a, b) for u, m, a, b in STATES]
WIDTH = len(ROWS[0])


def solve_basis(basis):
    """Fraction-free elimination on eleven exact interpolation equations."""
    matrix = [ROWS[i] + [TARGET[i]] for i in basis]
    previous_pivot = 1
    for col in range(WIDTH):
        pivot_row = next((r for r in range(col, WIDTH) if matrix[r][col]), None)
        if pivot_row is None:
            return None
        matrix[col], matrix[pivot_row] = matrix[pivot_row], matrix[col]
        pivot = matrix[col][col]
        for row in range(col + 1, WIDTH):
            factor = matrix[row][col]
            for j in range(col + 1, WIDTH + 1):
                numerator = pivot * matrix[row][j] - factor * matrix[col][j]
                quotient, remainder = divmod(numerator, previous_pivot)
                assert remainder == 0
                matrix[row][j] = quotient
            matrix[row][col] = 0
        previous_pivot = pivot

    result = [Fraction(0)] * WIDTH
    for i in reversed(range(WIDTH)):
        rhs = Fraction(matrix[i][-1]) - sum(matrix[i][j] * result[j] for j in range(i + 1, WIDTH))
        result[i] = rhs / matrix[i][i]
    denominator = lcm(*(coefficient.denominator for coefficient in result))
    return (denominator, *(int(coefficient * denominator) for coefficient in result))


def permute(bound, perm):
    denominator, constant, *rest = bound
    first, second = rest[:4], rest[4:]
    return (denominator, constant, *(first[perm[i]] for i in range(4)),
            *(second[PAIRS.index(tuple(sorted((perm[i], perm[j]))))] for i, j in PAIRS))


def all_bounds():
    exact = set()
    nonsingular = 0
    bases = 0
    for basis in combinations(range(len(ROWS)), WIDTH):
        bases += 1
        solution = solve_basis(basis)
        if solution is None:
            continue
        nonsingular += 1
        denominator, *coefficients = solution
        if all(sum(c * x for c, x in zip(coefficients, row)) <= denominator * value
               for row, value in zip(ROWS, TARGET)):
            assert gcd(*solution) == 1
            exact.add(solution)
    return exact, bases, nonsingular


def orbits(bounds):
    permutations = [(0, 1, 2, 3), (1, 0, 2, 3), (0, 1, 3, 2), (1, 0, 3, 2)]
    answer = {}
    for bound in bounds:
        orbit = {permute(bound, perm) for perm in permutations}
        assert orbit <= bounds
        answer[min(orbit)] = len(orbit)
    return sorted(answer.items())


def best_lower(bounds, moments):
    return max(Fraction(sum(c*x for c, x in zip(bound[1:], moments)), bound[0]) for bound in bounds)


def zero_possible(moments):
    total, u, m, a, b, um, ua, ub, ma, mb, ab = moments
    base = (u-um, m-um, total-u-m+um)
    left = (ua, ma, a-ua-ma)
    right = (ub, mb, b-ub-mb)
    if any(not (0 <= x <= n and 0 <= y <= n) for n, x, y in zip(base, left, right)):
        return False
    lower = sum(max(0, x+y-n) for n, x, y in zip(base, left, right))
    upper = sum(min(x, y) for x, y in zip(left, right))
    return lower <= ab <= upper


def check_small_populations(bounds):
    checked = 0
    for states in combinations_with_replacement(range(16), 4):
        moments = [sum(ROWS[state][i] for state in states) for i in range(WIDTH)]
        value = best_lower(bounds, moments)
        assert (value == 0) == zero_possible(moments)
        assert value <= sum(TARGET[state] for state in states)
        checked += 1
    for percent in range(101):
        p = Fraction(percent, 100)
        moments = [1] + [p]*4 + [p*p]*6
        assert best_lower(bounds, moments) == max(0, (5*p*p-2*p)/3, 2*p-1)
    return checked


def genuine_scan(x, bounds):
    cutoffs = (1, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 71)
    limit = 2*x+20
    prime = bytearray(b'\x01')*(limit+1)
    prime[:2] = b'\x00\x00'
    for s in range(2, isqrt(limit)+1):
        if prime[s]:
            prime[s*s::s] = bytes((limit-s*s)//s+1)
    omega = bytearray(limit+1)
    first_small = bytearray([cutoffs[-1]+1])*(limit+1)
    for s in range(2, limit+1):
        if not prime[s]:
            continue
        power = s
        while power <= limit:
            for t in range(power, limit+1, power):
                omega[t] += 1
            power *= s
        if s <= cutoffs[-1]:
            for t in range(2*s, limit+1, s):
                if first_small[t] > s:
                    first_small[t] = s
    chen = bytearray(prime[t] and omega[t+2] <= 2 for t in range(limit-1))
    columns = []
    for u in range(5, (2*x+8)//5+1, 6):
        a, m, b = 5*u-8, 5*u-2, 5*u+4
        rough_core = min(first_small[u], first_small[m])
        cut_a = min(rough_core, first_small[a]) if omega[a+2] <= 2 else 0
        cut_b = min(rough_core, first_small[b]) if omega[b+2] <= 2 else 0
        columns.append((a, m, 8*prime[u]+4*prime[m], 2*prime[a], prime[b], cut_a, cut_b))

    first = x+x//2+1
    first += (16-first) % 1050
    targets = range(first, 2*x+1, 1050)
    positive = [0]*len(cutoffs)
    lower_min = [None]*len(cutoffs)
    split_positive = [0]*len(cutoffs)
    split_min = [None]*len(cutoffs)
    joint_only = [0]*len(cutoffs)
    true_min = None
    for n in targets:
        cell_counts = [[[0]*16 for _ in range(3)] for _ in cutoffs]
        for a, m, core_bits, a_bit, b_bit, cut_a, cut_b in columns:
            if n-a <= 5:
                break
            eligible_a = cut_a and chen[n-a]
            eligible_b = cut_b and n-m > 5 and chen[n-m]
            if not (eligible_a or eligible_b):
                continue
            passes_to = max(cut_a if eligible_a else 0, cut_b if eligible_b else 0)
            state = core_bits + (a_bit if eligible_a else 0) + (b_bit if eligible_b else 0)
            for i, cutoff in enumerate(cutoffs):
                if cutoff >= passes_to:
                    break
                cell = int(bool(eligible_a and cutoff < cut_a)) + 2*int(bool(eligible_b and cutoff < cut_b))
                cell_counts[i][cell-1][state] += 1
        state_counts = [[sum(weights) for weights in zip(*cells)] for cells in cell_counts]
        true = sum(c*v for c, v in zip(state_counts[0], TARGET))
        true_min = true if true_min is None else min(true_min, true)
        for i, counts in enumerate(state_counts):
            assert sum(c*v for c, v in zip(counts, TARGET)) == true
            moments = [sum(c*row[j] for c, row in zip(counts, ROWS)) for j in range(WIDTH)]
            lower = best_lower(bounds, moments)
            assert (lower == 0) == zero_possible(moments) and lower <= true
            rounded = -(-lower.numerator//lower.denominator)
            positive[i] += rounded > 0
            lower_min[i] = rounded if lower_min[i] is None else min(lower_min[i], rounded)
            _, u, m, a, b, um, ua, ub, ma, mb, ab = moments
            only_a = max(0, ua+ma-a, um+ua-u, um+ma-m)
            only_b = max(0, ub+mb-b, um+ub-u, um+mb-m)
            separate = max(only_a, only_b, only_a+only_b-ab)
            assert separate <= lower
            joint_only[i] += separate == 0 and rounded > 0
            split_lower = sum(best_lower(bounds, [sum(c*row[j] for c, row in zip(cell, ROWS))
                                                   for j in range(WIDTH)]) for cell in cell_counts[i])
            assert lower <= split_lower <= true
            split_rounded = -(-split_lower.numerator//split_lower.denominator)
            split_positive[i] += split_rounded > 0
            split_min[i] = split_rounded if split_min[i] is None else min(split_min[i], split_rounded)
    print('genuine X, target count, minimum distinct non-small cores:', x, len(targets), true_min)
    print('cutoff; positive; minimum; positive only after joining; stratified positive; stratified minimum')
    for row in zip(cutoffs, positive, lower_min, joint_only, split_positive, split_min):
        print(*row)


if __name__ == '__main__':
    bounds, bases, nonsingular = all_bounds()
    representatives = orbits(bounds)
    print('basis choices, nonsingular, sharp minorants, symmetry classes')
    print(bases, nonsingular, len(bounds), len(representatives))
    print('orbit denominator constant U M A B UM UA UB MA MB AB')
    for bound, orbit_size in representatives:
        print(orbit_size, *bound)
    print('Independent zero test on four-atom populations:', check_small_populations(bounds))
    for argument in sys.argv[1:]:
        genuine_scan(int(argument), bounds)
