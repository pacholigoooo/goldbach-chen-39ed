"""Exact rational checks of the new high-divisor dictionary and Type I range."""

from fractions import Fraction as F


def run():
    varpi, delta, sigma = map(F, ('.0004', '.04', '.065'))
    half = F(1, 2)
    low_level = F('.00005')
    old_radius = F('.2499')
    new_min, new_max = F('.250005'), F('.250030')
    dense = F('.039')
    small, medium = (F('.037'), F('.038')), (F('.070'), F('.075'))
    dust_cap = F('.015')
    third_low = new_min - small[1] - medium[1] - dust_cap
    third_high = new_max - small[0] - medium[0]

    assert 54 * varpi + 15 * delta + 5 * sigma == F('.9466') < 1
    assert half - sigma < F('.44') < F('.46') < half - 2 * varpi - F('.01')
    assert old_radius + new_max + low_level == F('.49998') < half
    assert 2 * new_max + low_level < F('.50012') < half + 2 * varpi
    assert F('.4999') - low_level > F('.49984')
    assert 2 * new_max - F('.49984') == F('.00022')
    assert dense + F('.00022') < delta

    assert small[1] < dense
    assert medium[1] < small[0] + dense
    assert medium[1] < third_low < third_high < small[0] + medium[0] + dense
    assert F('.003') / old_radius > F('.011')
    assert 1 - F('.005') / dust_cap > F('.6')
    assert (small[1] - small[0]) / small[1] > F('.026')
    assert (medium[1] - medium[0]) / medium[1] > F('.066')
    assert (new_max - new_min) / third_high > F('.00017')

    extra = F('.011') * F('.6') * F('.026') * F('.066') * F('.00017')
    assert extra / 5 > F('3e-10')
    print('Type I parameter sum:', 54 * varpi + 15 * delta + 5 * sigma)
    print('raw dictionary mass lower bound:', extra)
    print('effective mass ratio added after the wheel relaxation:', extra / 5)
    print('all density, cross-level and dense-divisibility inequalities passed')


if __name__ == '__main__':
    run()
