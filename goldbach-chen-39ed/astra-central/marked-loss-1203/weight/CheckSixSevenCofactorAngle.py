"""Outward angle for a too-long actual four/five-prime prefix."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement
from math import ceil, factorial, floor

from CheckInteriorMinimumFees import MESH, SCALE, lower_rank_curve
from Chen39CompanionInverseCertificate import ratio_log_upper


GRID = 1000
HARMONIC_SCALE = 10**12
OUTPUT_SCALE = 10**18
CUTOFF = Q(".0045")
THRESHOLD = Q(".334625")


@cache
def harmonic_cell(index):
    left = max(CUTOFF, Q(index, GRID))
    right = Q(index+1, GRID)
    if right <= left:
        return 0
    return ceil(HARMONIC_SCALE*ratio_log_upper(right/left))


@cache
def prefix_coefficients(last, degree):
    """Ordered positive harmonic coefficients, before the factorial."""
    cells = [harmonic_cell(i) for i in range(last+1)]
    maximum = sum(cells)**degree
    if not maximum:
        return []
    width = (maximum.bit_length()+7)//8
    packed = int.from_bytes(
        b"".join(v.to_bytes(width, "little") for v in cells), "little",
    )
    raw = (packed**degree).to_bytes(width*(degree*last+1), "little")
    return [int.from_bytes(raw[i:i+width], "little")
            for i in range(0, len(raw), width)]


def angular_upper(prefix, threshold=THRESHOLD, tail=6):
    first = floor(GRID*threshold/prefix)
    last = ceil(GRID*(1-threshold)/tail)
    max_parameter = ceil(MESH*(1-threshold)*GRID/first)
    curve = lower_rank_curve(tail+1, max_parameter)
    denominator = HARMONIC_SCALE**prefix*SCALE*factorial(prefix-1)
    total = 0
    for i in range(first, last):
        y = Q(i, GRID)
        largest_mass = harmonic_cell(i)
        for j, coefficient in enumerate(prefix_coefficients(i, prefix-1)):
            if not coefficient:
                continue
            sum_lower = max(threshold, Q(i+j, GRID))
            sum_upper = min(1-tail*y, Q(i+j+prefix, GRID))
            if sum_lower > sum_upper:
                continue
            index = ceil(MESH*(1-sum_lower)/y)
            numerator = OUTPUT_SCALE*largest_mass*coefficient*curve[index]
            total += ceil(Q(numerator, denominator)/(1-sum_upper))
    return Q(total, OUTPUT_SCALE)


def selected_ten_upper(threshold, short_pair=Q(".04501"), prefix=4):
    """Rank ten after certifying that its first two factors are short."""
    tail = 10-prefix
    first = floor(GRID*(threshold-short_pair)/(prefix-2))
    last = ceil(GRID*(1-threshold)/tail)
    max_parameter = ceil(MESH*(1-threshold)*GRID/first)
    curve = lower_rank_curve(tail+1, max_parameter)
    denominator = 2*HARMONIC_SCALE**prefix*SCALE
    total = 0
    for i in range(first, last):
        y = Q(i, GRID)
        smallest_middle = max(0, floor(GRID*(threshold-short_pair))-(prefix-3)*(i+1))
        for middle in combinations_with_replacement(range(smallest_middle, i+1), prefix-3):
            suffix_mass = harmonic_cell(i)
            for position in middle:
                suffix_mass *= harmonic_cell(position)
            suffix_sum = i+sum(middle)
            for j, coefficient in enumerate(prefix_coefficients(middle[0], 2)):
                if not coefficient or Q(j, GRID) > short_pair:
                    continue
                sum_lower = max(threshold, Q(suffix_sum+j, GRID))
                sum_upper = min(
                    1-tail*y, Q(suffix_sum+j+prefix, GRID),
                    Q(suffix_sum+prefix-2, GRID)+short_pair,
                )
                if sum_lower > sum_upper:
                    continue
                index = ceil(MESH*(1-sum_lower)/y)
                numerator = OUTPUT_SCALE*suffix_mass*coefficient*curve[index]
                total += ceil(Q(numerator, denominator)/(1-sum_upper))
    return Q(total, OUTPUT_SCALE)


def report(label, angles, starting_balance=Q(".000019633576")):
    debit = 2*Q(".05")*sum(angles)
    balance = starting_balance-debit
    assert balance > 0
    print(label, "angular uppers, in 1e-18 units", *(ceil(OUTPUT_SCALE*a) for a in angles))
    print("combined debit up", ceil(OUTPUT_SCALE*debit))
    print("retained balance down", floor(OUTPUT_SCALE*balance))


def main():
    report("P7/P6", [angular_upper(prefix) for prefix in (4, 5)])
    report("P6/P6", [selected_ten_upper(Q(".220"))]
           + [angular_upper(prefix, Q(".279")) for prefix in (4, 5)])
    selected = selected_ten_upper(Q(".270"), Q(".04901"), 5)
    report("P5/P6 with label budget .499", [selected]
           + [angular_upper(prefix, Q(".229")) for prefix in (4, 5)],
           starting_balance=Q(".000581015691"))
    report("P5/P6 with label budget .490", [selected]
           + [angular_upper(prefix, Q(".220")) for prefix in (4, 5)],
           starting_balance=Q(".000581015691"))


if __name__ == "__main__":
    main()
