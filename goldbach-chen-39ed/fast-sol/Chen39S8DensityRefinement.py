"""Rational midpoint certificates for the corrected Cai S8 stock."""

from fractions import Fraction
from functools import cache
from math import factorial

from chen39_p11_redteam import SCALE, ceil_div, linear_sieve_boxes, log_interval


LOW_A = Fraction(1, 13)
LOW_B = Fraction(5, 42)
CUT_C = Fraction(200, 629)
CUT_D = Fraction(100, 381)
TUNED_D = Fraction(51, 200)
MOVED_B = Fraction(23, 200)
MOVED_D = Fraction(521, 2000)
PREVIOUS_FACTOR = Fraction("1.362")
NEW_FACTOR = Fraction("1.36069")


def midpoint(lo, hi, inside_log, curvature, cells=1 << 15):
    """Integrate log(inside_log(t))/t, using an absolute f'' bound."""
    step = (hi - lo) / cells
    first = lo + step/2
    total_lo = total_hi = 0
    for j in range(cells):
        t = first + j*step
        g = inside_log(t)
        enclosure = log_interval(g)
        total_lo += enclosure.lo*t.denominator // t.numerator
        total_hi += ceil_div(enclosure.hi*t.denominator, t.numerator)
    error = curvature * (hi - lo)**3 / (24*cells*cells)
    return step*Fraction(total_lo, SCALE) - error, step*Fraction(total_hi, SCALE) + error


@cache
def mixed_stock(a, b, cutoff):
    """The two ordered small coordinates lie in [a,b] and [cutoff,(1-x)/2]."""
    k = 1/cutoff - 1
    lo, hi = 1/b - 1, 1/a - 1
    assert lo >= 2 and k <= 3
    assert 1 <= k - (k + 1)/(lo + 1)
    return midpoint(lo, hi, lambda t: k - (k + 1)/(t + 1), 1)


@cache
def triangle_stock(cutoff):
    """The least coordinate is at least cutoff, as in S9 and S10."""
    hi = 1/cutoff - 1
    assert 2 <= hi <= 3
    return midpoint(Fraction(2), hi, lambda t: t - 1, 2, cells=1 << 13)


def mixed_sieve_upper():
    n = 256
    log2 = log_interval(Fraction(2))
    harmonic = sum(Fraction(1, k) for k in range(1, n + 1))
    gamma = harmonic - 8*Fraction(log2.hi, SCALE) - Fraction(1, 2*n)
    gamma_lower = Fraction("0.577214")
    assert gamma_lower < gamma
    exp_gamma_lower = sum(gamma_lower**j/factorial(j) for j in range(10))
    d1 = Fraction(19, 40) - Fraction(1, 10**12)
    d2 = Fraction(1, 40)
    h = Fraction(1, 4) - Fraction(1, 10**13)
    lam = Fraction(1, 200)
    factor = d1*d2/(4*lam*(h - lam)*exp_gamma_lower)
    assert factor < Fraction("1.360683")
    assert factor*(1 + Fraction(1, 10**6)) < NEW_FACTOR

    # Comparing the original switch to a single forward mark at least .115.
    gamma_upper = Fraction(29, 50)
    assert harmonic - 8*Fraction(log2.lo, SCALE) < gamma_upper
    exp_upper = sum(gamma_upper**j/factorial(j) for j in range(10))
    exp_upper += gamma_upper**10/(factorial(10)*(1 - gamma_upper/11))
    assert exp_upper < Fraction("1.79")
    forward_lower = d1*d2/(4*lam*(Fraction(1, 4) - MOVED_B/2)*Fraction("1.79"))
    largest_log_argument = (1 - MOVED_B - MOVED_D)/MOVED_D
    assert Fraction(log_interval(largest_log_argument).hi, SCALE) < Fraction("0.89")
    assert NEW_FACTOR*Fraction("0.89")/(1 - CUT_D) < Fraction("1.65") < Fraction("1.71") < forward_lower
    return factor


def tune_d(b, new_d, linear_upper):
    """Interval for old minus new S6 + C(S8 + 2*S10), at fixed b."""
    assert b < new_d < CUT_C and Fraction(1, 4) < new_d < CUT_D
    assert Fraction(19, 40) - 3*LOW_A < new_d
    assert 1 < b + new_d + 2*CUT_C
    assert CUT_D + 2*CUT_C < 1 and 1 < LOW_A + 3*CUT_C
    assert (Fraction(19, 40) - new_d)/LOW_A < 3

    high_lo = Fraction(19, 40) - Fraction(1, 10**9)
    high_hi = Fraction(19, 40)
    ratio_lo = CUT_D*(high_hi - new_d)/(new_d*(high_hi - CUT_D))
    ratio_hi = CUT_D*(high_lo - new_d)/(new_d*(high_lo - CUT_D))
    s6_lo = Fraction(linear_upper.lo*log_interval(ratio_lo).lo, SCALE**2)
    s6_hi = Fraction(linear_upper.hi*log_interval(ratio_hi).hi, SCALE**2)

    old_s8, new_s8 = mixed_stock(b, CUT_D, CUT_D), mixed_stock(b, new_d, new_d)
    old_s10, new_s10 = triangle_stock(CUT_D), triangle_stock(new_d)
    stock_lo = new_s8[0] - old_s8[1] + 2*(new_s10[0] - old_s10[1])
    stock_hi = new_s8[1] - old_s8[0] + 2*(new_s10[1] - old_s10[0])
    return s6_lo - NEW_FACTOR*stock_hi, s6_hi - NEW_FACTOR*stock_lo


def main():
    s8 = mixed_stock(LOW_B, CUT_D, CUT_D)
    overlap = mixed_stock(LOW_B, CUT_D, CUT_C)
    s7 = mixed_stock(LOW_A, CUT_C, CUT_C)
    s9, s10 = triangle_stock(CUT_C), triangle_stock(CUT_D)

    assert Fraction("0.72063715") < s8[0] <= s8[1] < Fraction("0.72063717")
    assert Fraction("0.43204160") < overlap[0] <= overlap[1] < Fraction("0.43204162")
    assert Fraction("0.28859553") < s8[0] - overlap[1] <= s8[1] - overlap[0] < Fraction("0.28859557")
    assert s7[1] < Fraction("0.78354724")
    assert s9[1] + s10[1] < Fraction("0.10990668")
    print(f"S8 mother interval [{float(s8[0]):.12f}, {float(s8[1]):.12f}]")
    print(f"S7∩S8 mother interval [{float(overlap[0]):.12f}, {float(overlap[1]):.12f}]")
    print(f"S7 mother upper {float(s7[1]):.12f}")
    print(f"S9+S10 mother upper {float(s9[1] + s10[1]):.12f}")

    c = mixed_sieve_upper()
    print(f"HBL factor upper before low-rank and asymptotic losses {float(c):.12f}")
    old_stock = Fraction("1.7828")
    new_stock = Fraction("0.78354724") + Fraction("0.72063717") + Fraction("0.0094") + Fraction("0.0484") + 2*Fraction("0.10990668")
    s8_saving = PREVIOUS_FACTOR*Fraction("0.721") - NEW_FACTOR*Fraction("0.72063717")
    switch_saving = PREVIOUS_FACTOR*old_stock - NEW_FACTOR*new_stock
    revised_p11 = Fraction("0.0263584") + switch_saving
    assert s8_saving > Fraction("0.001438")
    assert switch_saving > Fraction("0.00369")
    assert revised_p11 > Fraction("0.03005")
    print(f"S8 saving {float(s8_saving):.12f}, six-term saving {float(switch_saving):.12f}")
    print(f"revised six-term P11 budget {float(revised_p11):.12f}")

    _, upper_function = linear_sieve_boxes()
    linear_upper = upper_function(Fraction(5))
    old_b_tuning = tune_d(LOW_B, TUNED_D, linear_upper)
    assert old_b_tuning[0] > Fraction("0.00151")
    print(f"old b, d=0.255: joint saving > 0.00151 (lower {float(old_b_tuning[0]):.12f})")
    moved_b_low_d = tune_d(MOVED_B, TUNED_D, linear_upper)
    assert moved_b_low_d[1] < Fraction("-0.00065")
    print(f"b=0.115, d=0.255: joint cost increase > 0.00065 (upper saving {float(moved_b_low_d[1]):.12f})")
    moved_b_tuning = tune_d(MOVED_B, MOVED_D, linear_upper)
    assert moved_b_tuning[0] > Fraction("0.00010")
    print(f"b=0.115, d=0.2605: joint saving > 0.00010 (lower {float(moved_b_tuning[0]):.12f})")


if __name__ == "__main__":
    main()
