"""Lower box sums for four cofactor marginals on the all-composite right bank."""

from fractions import Fraction as Q
from math import floor
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from CheckUniqueMinimumCompositeCells import STRONG, WEAK, display
from Chen39InteriorExcisionCertificate import TIGHT_EULER_LO, TIGHT_EULER_HI

GRID = 10000
SCALE = 10**15
LEVEL = Q(".4993")
LIMIT = floor(GRID*LEVEL)
OLD_BUDGET = Q(".004484148")


def multiply(left, right):
    """Multiply positive scaled measures, rounding every coefficient down."""
    maximum = sum(left)*sum(right)
    if maximum == 0:
        return [0]*(LIMIT+1)
    width = (maximum.bit_length()+7)//8
    size = width*(LIMIT+1)

    def pack(values):
        return int.from_bytes(b"".join(v.to_bytes(width, "little") for v in values), "little")

    # Each exact coefficient is at most maximum, so bytes do not carry to neighbors.
    raw = ((pack(left)*pack(right)) % (1 << (8*size))).to_bytes(size, "little")
    return [int.from_bytes(raw[j:j+width], "little")//SCALE for j in range(0,size,width)]


def divided_powers(low, high, maximum):
    """Unordered primes. Index i records the upper endpoint of the physical box."""
    assert GRID*low == int(GRID*low) and GRID*high == int(GRID*high)
    # Integral over ((i-1)/GRID, i/GRID] of dx/x is at least 1/i.
    atom = [SCALE//i if GRID*low < i <= GRID*high else 0 for i in range(LIMIT+1)]
    powers = [[SCALE]+[0]*LIMIT]
    for j in range(1, maximum+1):
        powers.append([value//j for value in multiply(powers[-1],atom)])
    return powers


def add_largest_prime(result, measure, number_of_tags):
    for i, weight in enumerate(measure):
        # The cofactor density 1/(1-sum x) uses a lower endpoint for the sum.
        result[i] += (weight*GRID)//(GRID-i+number_of_tags)


def calibrated_masses():
    strong_powers = divided_powers(Q(".0761"), LEVEL, 3)
    weak_low = divided_powers(Q(".0283"), Q(".0759"), 6)
    weak_high = divided_powers(Q(".0759"), LEVEL, 5)
    strong = [0]*(LIMIT+1)
    for j in range(1,4):
        add_largest_prime(strong,strong_powers[j],j)
    weak = [0]*(LIMIT+1)
    for j in range(1,7):
        for k in range(7-j):
            add_largest_prime(weak,multiply(weak_low[j],weak_high[k]),j+k)
    weak_all = [0]*(LIMIT+1)
    for j, row in enumerate(divided_powers(Q(".0283"),LEVEL,6)[1:],1):
        add_largest_prime(weak_all,row,j)
    strong_pair = multiply(strong,strong)
    chosen_measure = multiply(strong_pair,weak)
    all_measure = multiply(strong_pair,weak_all)
    euler = TIGHT_EULER_LO**3 * STRONG**2 * WEAK
    euler_up = TIGHT_EULER_HI**3 * STRONG**2 * WEAK
    minimum = Q(".1249")
    assert 4*minimum > LEVEL
    rows = {}
    for level in map(Q, (".43", ".45", ".46", ".47", ".48", ".495", ".4993")):
        stop = floor(GRID*level)+1
        chosen = euler*sum(chosen_measure[:stop])/SCALE
        full = euler*sum(all_measure[:stop])/SCALE
        # If all tags exceed this minimum, there are exactly three throughout.
        high = euler_up*max(Q(0),level-3*minimum)**3/(6*(minimum*(1-minimum))**3)
        rows[level] = (chosen, full, full-high)
    return rows


def main():
    masses = calibrated_masses()
    for level, bounds in masses.items():
        print("tag level", level, "weak minimum / all owners / beyond sibling cells",
              *(display(x,12,upper=False) for x in bounds))
    lower = masses[LEVEL][2]
    print("negative mixed error allowed", display(lower-OLD_BUDGET,12,upper=False),
          "relative tolerance lower", display(1-OLD_BUDGET/lower,8,upper=False))
    assert masses[Q(".48")][0] > Q(".006071631686")
    assert masses[Q(".43")][2] > OLD_BUDGET
    assert lower > Q(".009689292338")
    assert lower-OLD_BUDGET > Q(".005205144338")
    assert 1-OLD_BUDGET/lower > Q(".5372")
    euler_lower = TIGHT_EULER_LO**3 * STRONG**2 * WEAK
    euler_upper = TIGHT_EULER_HI**3 * STRONG**2 * WEAK
    print("all-prime local benchmark", display(euler_lower,12,upper=False), display(euler_upper,12))


if __name__ == "__main__":
    main()
