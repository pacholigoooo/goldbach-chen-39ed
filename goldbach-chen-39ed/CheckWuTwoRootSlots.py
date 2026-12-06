"""Exact exponent budget for one two-root Chen sieve box, using Zheng's two estimates."""

from fractions import Fraction as F


HALF = F(1, 2)
EPS = F("0.00002")
E = F("0.00015")
T = F("0.003")
BV = F("0.49998")


def certificate(k, d, first, second):
    """Return (nu_min, Type III first slot) or None, for two specified label loads."""
    labels = first + second
    if not F(".025") <= k <= F(".040") or d > F(".4997"):
        return None
    # Type II uses s=min(nu-E,d-T), r=d-s. The two affine cases have
    # opposite slopes in nu. Their worst endpoints are nu_min and 1/2.
    if (d - T < labels + EPS or d + HALF > 1 - EPS
            or 22 * k + 5 * d + 12 * T + 9 * HALF > 8 - EPS
            or 40 * k + 10 * d + 24 * T + 19 * HALF > 16 - EPS
            or 5 * k + 2 * T > BV - EPS
            or max(d + E + F(3, 2) * k + F(1, 4),
                   T + F(3, 2) * (k + HALF)) > 1 - EPS):
        return None
    nu = max(F(1, 3) + F(".0001"), labels + EPS + E, 2 * d / 3 + EPS,
             (22 * k + 17 * d + 12 * E - 8 + EPS) / 3,
             (40 * k + 34 * d + 24 * E - 16 + EPS) / 5,
             d + E - (BV - 5 * k - EPS) / 2)
    if nu > F(".3999") or 1 - nu < k + d + EPS:
        return None
    # A is the lower bound for the sum of the three smooth exponents.
    a = F(3, 2) * (1 - nu)
    lower = max(first + EPS, 3 * k + 4 * d - 2 * a + 2 * EPS)
    upper = min(d - second - EPS, 1 + a - 4 * k - 3 * d - EPS,
                4 * a - 7 * k - 6 * d - 4 * EPS)
    if lower > upper:
        return None
    r3 = (lower + upper) / 2
    verify(k, d, first, second, nu, r3)
    return nu, r3


def verify(k, d, first, second, nu_min, r3):
    """Check the original inequalities directly at every piecewise-linear endpoint."""
    nu_values = {nu_min, HALF}
    split = d - T + E
    if nu_min < split < HALF:
        nu_values.add(split)
    for nu in nu_values:
        s = min(nu - E, d - T)
        r = d - s
        assert nu > s and 4 * k + r < s and 2 * d / 3 < nu and d + nu < 1
        assert 22 * k + 17 * r + 5 * s + 9 * nu < 8
        assert 40 * k + 34 * r + 10 * s + 19 * nu < 16
        assert 5 * k + 2 * r < BV and r + F(3, 2) * (k + nu) < 1
        assert first + second < s
    sigma = HALF - nu_min
    assert F(1, 10) < sigma < F(1, 6) and HALF + sigma > k + d
    s3 = d - r3
    a = F(3, 4) + F(3, 2) * sigma
    assert first < r3 and second < s3
    assert max(4 * k + 4 * r3 + 3 * s3 - 1,
               F(7, 4) * (k + r3) + F(3, 2) * s3,
               F(3, 2) * (k + r3) + 2 * s3) < a


if __name__ == "__main__":
    # A finite grid just selects examples. All reported inequalities use rationals.
    for k in map(F, (".032", ".035")):
        for b1, b2 in ((".32483", "0"), (".350", "0"), (".360", "0"),
                       (".372", "0"), (".256", ".116")):
            for j in range(49970, 47000, -1):
                d = F(j, 100000)
                proof = certificate(k, d, F(b1), F(b2))
                if proof is not None:
                    nu, r3 = proof
                    print(f"k={float(k):.3f} labels={b1}+{b2} D={float(d):.5f} "
                          f"sigma={HALF-nu} r3={r3}")
                    break
