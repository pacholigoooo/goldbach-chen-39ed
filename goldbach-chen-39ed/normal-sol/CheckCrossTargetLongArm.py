"""Certify finite same-right pairs in the true k=1 long-divisor layer.

The near pairs use either order of the prime and semiprime w types at the
minimum positive shift for their common r and wheel. Two far pairs share
the first prime-w endpoint and have coprime products p*w at their endpoints.
The right arm is fixed within each pair. The companion t=661 is below the
asymptotic cutoff (log X)^40.
"""

from functools import cache
from math import gcd

from CheckMinCenterCompanionCounterexample import (
    ROW,
    T,
    V_MINUS,
    V_PLUS,
    V0,
    V1,
    WHEEL,
    X,
    certified_arithmetic,
    check as check_right_arms,
)


R_NEAR = 2000003
RHO_NEAR = 100000000000000003
S_SEMI_LATER = 3499994750007874988187517718723421915005647056429816609430671751
S_SEMI_EARLIER = 3499994750007874988187517718723421914913654561429816606670897951
R_FAR = 3000017
RHO_FAR = 1000000000000000003
S_FAR_PRIME = 2499985833413610656206281497738179483649592652308303586281123559
S_FAR_SEMI = 2499985833413610656206281497738179483649833191006529363834326559
RHO_CLOSER = 100000100000000029
S_CLOSER = 2499985833413610656206281497738179483649719229426165624103896359


def check():
    check_right_arms()
    arb, fmpz = certified_arithmetic()
    m0 = 5 * WHEEL
    row_p = 5 * ROW - 2
    half = arb(1) / 2
    assert arb(T) < arb(X).log()**40

    @cache
    def prime(value):
        assert fmpz(value).is_prime() == 1, f"Unproved primality: {value}"

    def left_point(r, s, rho=1):
        prime(r)
        prime(s)
        # r in (X^.08, X^.10], d=s>X^.20, and k=1.
        assert r**25 > X**2 and r**10 <= X and s**5 > X and r < s
        p = r * s
        w, rem = divmod(p + 2, 5)
        assert X < 2 * p <= 2 * X and rem == 0
        assert p % m0 == row_p and w % WHEEL == ROW
        assert gcd(p, w) == 1
        if rho == 1:
            prime(w)
            signed_weight = -arb(1)
        else:
            sigma, rem = divmod(w, rho)
            assert rem == 0 and rho < sigma
            prime(rho)
            prime(sigma)
            signed_weight = 2 * arb(rho).log() * arb(sigma).log() / arb(w).log()**2
            assert 0 < signed_weight < half
        return p, w, signed_weight

    near_prime = left_point(R_NEAR, S_SEMI_LATER)
    near_semi = left_point(R_NEAR, S_SEMI_LATER + m0, RHO_NEAR)
    earlier_semi = left_point(R_NEAR, S_SEMI_EARLIER, RHO_NEAR)
    later_prime = left_point(R_NEAR, S_SEMI_EARLIER + m0)
    far_prime = left_point(R_FAR, S_FAR_PRIME)
    far_semi = left_point(R_FAR, S_FAR_SEMI, RHO_FAR)

    near_pairs = (near_prime, near_semi), (earlier_semi, later_prime)
    far_pairs = (near_prime, far_prime), (near_prime, far_semi)
    for first, second in near_pairs:
        assert gcd(first[0], second[0]) == R_NEAR
        assert second[0] - first[0] == m0 * R_NEAR
    assert R_NEAR != R_FAR
    for first, second in far_pairs:
        p, w, _ = first
        pp, ww, _ = second
        assert X < 25 * (pp - p) and 50 * (pp - p) < 3 * X
        assert gcd(p * w, pp * ww) == 1

    # On k=1 with d=s prime, -mu(d) log(d)/log(dk)=1. After dividing
    # by the common positive right weight, each term is mu(v)*signed_weight.
    for v, mu_v in ((V_PLUS, -1), (V_MINUS, 1)):
        assert V0 < v <= V1
        u, rem = divmod(v + 2, 5)
        assert rem == 0
        right_product = v * u * (v + 6) * (v + 8)
        for first, second in near_pairs + far_pairs:
            for p, w, _ in (first, second):
                n = v + p
                assert 3 * X < 2 * n <= 4 * X
                assert n % m0 == (2 * row_p) % m0 and n % 30 == 16
                assert gcd(w, v) == 1
        for first, second in near_pairs:
            coefficient_sum = mu_v * (first[2] + second[2])
            assert -mu_v * coefficient_sum > half
        for expected_sign, (first, second) in zip((1, -1), far_pairs):
            for p, w, _ in (first, second):
                assert gcd(p * w, right_product) == 1
            product = (mu_v * first[2]) * (mu_v * second[2])
            assert expected_sign * product > 0
    return m0 * R_NEAR


if __name__ == "__main__":
    shift = check()
    print(f"Certified two near pairs at the minimum common-wheel shift {shift}.")
    print("Their normalized paired sum is greater than 1/2 on the positive right arm.")
    print("Certified two coprime far pairs with opposite product signs on either fixed arm.")
    print(f"Finite example at X=10^70 with t={T} below (log X)^40.")
