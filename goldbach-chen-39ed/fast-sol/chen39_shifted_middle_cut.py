"""Integer interval certificate for the Cai balance with middle cut 23/200."""

from fractions import Fraction as Fr
from math import factorial

from chen39_p11_redteam import (
    SCALE,
    Bound,
    integrate_interval,
    linear_sieve_boxes,
    log_interval,
    monotone_log_range,
    rational_interval,
)


A = Fr(1, 13)
B = Fr(23, 200)
C = Fr(200, 629)
D = Fr(100, 381)
LEVEL = Fr(19, 40) - Fr(1, 10**12)
EDGE = LEVEL - 2 * A
H = Fr(1, 4) - Fr(1, 10**13)


def moved_positive_terms():
    f0, F0 = linear_sieve_boxes()
    f5, F5 = f0(Fr(5)), F0(Fr(5))

    def vector(left, right=None):
        return F5 * f0(left, right) + (f5 - F5) * F0(left, right)

    def two_marks(left, right, argument):
        def box(lo, hi):
            middle = min(hi, max(lo, LEVEL / 2))
            density = rational_interval(
                LEVEL / (middle * (LEVEL - middle)),
                max(LEVEL / (end * (LEVEL - end)) for end in (lo, hi)),
            )
            return (
                density * vector((LEVEL - hi) / A, (LEVEL - lo) / A)
                * monotone_log_range(argument(lo), argument(hi))
            )

        return integrate_interval(left, right, 16384, box)

    s3 = two_marks(2 * A, A + B, lambda t: (t - A) / A)
    s3 += two_marks(A + B, 2 * B, lambda t: B / (t - B))
    s4 = two_marks(A + B, 2 * B, lambda t: (t - B) * (t - A) / (A * B))
    s4 += two_marks(2 * B, EDGE, lambda t: B * (t - A) / (A * (t - B)))
    return {"S2": vector(LEVEL / B), "S3": s3, "S4": s4}


def switched_terms():
    def first_small_stock(lower, cutoff):
        # Integrate over the second label in [cutoff, (1-t)/2] first.
        def box(left, right):
            log_range = monotone_log_range(
                (1 - right - cutoff) / cutoff, (1 - left - cutoff) / cutoff
            )
            return log_range * rational_interval(
                1 / (right * (1 - right)), 1 / (left * (1 - left))
            )

        return integrate_interval(lower, cutoff, 32768, box)

    def all_large_stock(cutoff):
        end = (1 - cutoff) / cutoff
        return integrate_interval(
            Fr(2), end, 16384,
            lambda lo, hi: monotone_log_range(lo - 1, hi - 1) * rational_interval(1 / hi, 1 / lo),
        )

    def four_low(lo, hi):
        first = monotone_log_range(lo / A, hi / A)
        rest = monotone_log_range(B / hi, B / lo)
        return (
            rational_interval(Fr(".5617") / 2) * first * rest * rest
            * rational_interval(1 / hi**2, 1 / lo**2)
        )

    def prefix(t):
        # Integral over A <= t1 <= t2 <= t of dt1/t1 dt2/t2^2.
        return rational_interval(1 / A) - (
            (rational_interval(1) + log_interval(t / A)) * rational_interval(1 / t)
        )

    def four_mixed(lo, hi):
        first = Bound(prefix(lo).lo, prefix(hi).hi)
        last = monotone_log_range((EDGE - hi) / B, (EDGE - lo) / B)
        return rational_interval(Fr(".5644")) * first * last * rational_interval(1 / hi, 1 / lo)

    return {
        "S7": first_small_stock(A, C),
        "S8": first_small_stock(B, D),
        "S9+S10": all_large_stock(C) + all_large_stock(D),
        "S11": integrate_interval(A, B, 16384, four_low),
        "S12": integrate_interval(A, B, 16384, four_mixed),
    }


def multipliers():
    log2_upper = Fr(log_interval(Fr(2)).hi, SCALE)
    gamma_lower = sum(Fr(1, n) for n in range(1, 129)) - 7 * log2_upper - Fr(1, 256)
    assert gamma_lower > Fr(".5772")
    exp_lower = sum(Fr(".5772") ** n / factorial(n) for n in range(9))
    second_cut = Fr(1, 200)
    switch = LEVEL * Fr(1, 40) / (4 * second_cut * (H - second_cut) * exp_lower)
    assert switch < Fr("1.36075")

    def tail(cut):
        s = H / cut
        assert s >= 2
        dickman = 3 - 2 * log2_upper - (Fr(11, 4) - 2 * log2_upper) / s
        return LEVEL * Fr(1, 40) / (cut * dickman)

    close_cut = H - Fr(1, 10**13)
    tails = tail(A) + tail(B) + 2 * LEVEL * Fr(1, 40) / (2 * H * close_cut)
    assert tails < Fr(".424")
    return switch, tails


def wider_switch():
    def ends(box):
        return Fr(box.lo, SCALE), Fr(box.hi, SCALE)

    small_lo, small_hi = ends(log_interval(Fr(2)) + log_interval(Fr(17, 10)))
    med_lo, med_hi = ends(log_interval(Fr(19, 16)))
    _, r_hi = ends(log_interval(Fr(52, 25)))
    assert small_hi < Fr("1.224") and med_hi < Fr(".172") and r_hi < Fr(".733")
    mean_lo = Fr(".03") / med_hi + 6 * Fr(".012") / small_hi
    mean_hi = Fr(".03") / med_lo + 6 * Fr(".012") / small_lo
    assert Fr(".233") < mean_lo <= mean_hi < Fr(".234")
    variance = (Fr(".03") ** 2 + 6 * Fr(".012") ** 2) / 4 + Fr(".001") ** 2
    assert variance == Fr(".000442")

    def inverse_mean(level):
        central = level - Fr(".234")
        return 1 / central + variance / (central**2 * (level - Fr(".292")))

    common = Fr(".172") * Fr("1.224") ** 6 / (7 * factorial(6))
    prime = Fr(".671") * common * inverse_mean(Fr(".4749"))
    semiprime = Fr(".8") * Fr(".733") * common * inverse_mean(Fr(".3929"))
    assert prime < Fr(".00033") and semiprime < Fr(".00044")
    print("Seven-label debit bounds", float(prime), float(semiprime))


def main():
    # Pointwise hypotheses and the old uniform Buchstab envelopes on S11 and S12.
    assert A <= B < D < C < Fr(1, 3)
    assert 1 < A + 3 * C and 1 < B + D + 2 * C
    assert LEVEL - 3 * A < D and 2 * B < EDGE and 1 < 4 * D
    assert (1 - 4 * B) / B > Fr("4.4") and (1 - EDGE - 2 * B) / B > Fr("3.7")

    values = moved_positive_terms() | switched_terms()
    for name, interval in values.items():
        print(name, f"[{interval.lo / SCALE:.10f}, {interval.hi / SCALE:.10f}]")

    lower = {"S2": Fr("1.5988"), "S3": Fr(".1871"), "S4": Fr(".4474")}
    upper = {
        "S7": Fr(".7836"), "S8": Fr(".7544"), "S9+S10": Fr(".10993"),
        "S11": Fr(".0069"), "S12": Fr(".0416"),
    }
    for name, value in lower.items():
        assert Fr(values[name].lo, SCALE) > value, name
    for name, value in upper.items():
        assert Fr(values[name].hi, SCALE) < value, name
    switch, tails = multipliers()

    positive = 3 * Fr("2.4287") + sum(lower.values()) - Fr("3.8071") - Fr("3.1119")
    switched = sum(upper.values()) + upper["S9+S10"]
    net = positive - Fr("1.36075") * switched - Fr(".424") * Fr(".257")
    assert net > Fr(".033")
    print("Switch multiplier <=", float(switch), "Sum of tail multipliers <=", float(tails))
    print("Fourfold net rational lower", net, float(net), "before perturbations")
    wider_switch()


if __name__ == "__main__":
    main()
