"""Lower-integrate sorted high prime labels with the fifth-power wheel lift."""

from collections import defaultdict
from fractions import Fraction as F


SCALE = 10**24
UNIT = 10_000
BIN = 10
OLD_RADIUS = 2499
NEW_LOW, NEW_HIGH = 2501, 2531
DUST_CUTOFF, DUST_CAP = 150, 500
DENSE = 210


def lower_mass(dust_left):
    """Dust exponent lies in [left,left+BIN], all labels above the dust cutoff."""
    dust_right = dust_left + BIN
    states = {(0, 0): SCALE}
    terminal = 0
    for lo in range(DUST_CUTOFF, NEW_HIGH, BIN):
        hi = lo + BIN
        additions = defaultdict(int)
        for (count, lower_sum), mass in states.items():
            if hi > dust_left + lower_sum + DENSE:
                continue
            next_sum = lower_sum + lo
            next_count = count + 1
            smallest_final = NEW_LOW - dust_right - next_sum - next_count * BIN
            if smallest_final <= hi:
                continue
            next_mass = mass * BIN // hi
            additions[next_count, next_sum] += next_mass
            largest_final = NEW_HIGH - dust_left - next_sum
            if largest_final <= dust_left + next_sum + DENSE:
                terminal += next_mass * (NEW_HIGH - NEW_LOW) // largest_final
        for key, value in additions.items():
            states[key] = states.get(key, 0) + value
    return F(terminal, SCALE)


def run():
    varpi, delta, sigma = F('.00325'), F('.029'), F('.065')
    assert 54 * varpi + 15 * delta + 5 * sigma < 1
    assert F('.44') > F(1, 2) - sigma
    assert F('.46') < F(1, 2) - 2 * varpi - F('.01')
    assert 2 * F(NEW_HIGH, UNIT) + F('.00005') < F(1, 2) + 2 * varpi
    assert F(DENSE, UNIT) + 2 * F(NEW_HIGH, UNIT) - F('.49984') < delta
    assert F('.49984') - F(OLD_RADIUS, UNIT) > F(OLD_RADIUS, UNIT)
    masses = [lower_mass(lo) for lo in range(0, DUST_CAP, BIN)]
    smallest = min(masses)
    dust_full_ratio = F(DUST_CUTOFF, OLD_RADIUS)
    dust_survival = 1 - F('.017') / F(DUST_CAP, UNIT)
    certified = smallest * dust_full_ratio * dust_survival
    print('number of dust bins:', len(masses))
    print('minimum core mass:', smallest, f'({float(smallest):.12g})')
    print('full-normalized added mass:', certified, f'({float(certified):.12g})')
    print('worst dust bin:', masses.index(smallest) * BIN, '/ 10000')
    assert certified > F('0.00001')


if __name__ == '__main__':
    run()
