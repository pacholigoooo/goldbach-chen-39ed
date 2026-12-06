"""Rational certificates for the fixed-five row with three high bands."""

from fractions import Fraction as Q
from math import factorial

from Chen39P2ElevenShortCertificate import (
    EULER_HI,
    OUTPUT_SCALE,
    ceiling_scaled,
    check_euler,
    companion_tail,
    inverse_q,
    linear_functions,
    log_interval,
    mixed_bounds,
    outward,
    short_budgets,
)
from Chen39CofactorP2MomentCertificate import RHO_MESH, dickman_lower


def mixed_two_moments(a, c, b):
    rho, prefix = dickman_lower()
    mean = (c + b) / a
    second_moment = ((c + b)**2 + (c**2 + b**2) / 2) / a**2

    def upper(level):
        u = level / (2 * a)
        assert 1 <= u
        i = (u * RHO_MESH).__floor__()
        integral = Q(prefix[i], RHO_MESH * OUTPUT_SCALE)
        integral += (u - Q(i, RHO_MESH)) * Q(rho[i + 1], OUTPUT_SCALE)
        rho_upper = 1 - log_interval(min(Q(2), u))[0]
        denominator = integral - min(mean, rho_upper * mean + second_moment / 2)
        assert denominator > 0
        return EULER_HI / denominator

    return upper


def forward_budgets(a, c, b, level, bins, use_second_moment):
    f, F = linear_functions()
    v_depth, q_depth = Q(61, 10), Q(15, 2)
    t_depth = (level - c * v_depth - b * q_depth) / a
    ft, fv, fq = (f(s) for s in (t_depth, v_depth, q_depth))
    Ft, Fv, Fq = (F(s) for s in (t_depth, v_depth, q_depth))
    base = ft * Fv * Fq + Ft * fv * Fq + Ft * Fv * fq - 2 * Ft * Fv * Fq
    assert max(Ft, Fv, Fq) < 2

    short_cut = (1 - a) / 3
    assert level - short_cut > 2 * a
    # Only the Lipschitz-CDF branch is used at these radii. The third
    # independent nonnegative jump adds b to the first-moment cost.
    mixed_upper = mixed_two_moments(a, c, b) if use_second_moment else mixed_bounds(a, c + b)
    v_depths = tuple(Q(j, 4) for j in range(8, 33))
    q_depths = (Q(6), Q(8))
    split_depths = [(c * sv + b * sq, F(sv) * F(sq)) for sv in v_depths for sq in q_depths]
    step = (short_cut - a) / bins
    total = 0
    for i in range(bins):
        lo = a + i * step
        residual = level - lo - step
        assert residual > max(split for split, _ in split_depths)
        vector = min(F((residual - split) / a) * aux for split, aux in split_depths)
        total += ceiling_scaled(step * min(mixed_upper(residual), vector) / (2 * lo))
    return base, Q(total, OUTPUT_SCALE)


def certify():
    check_euler()
    a, c = Q(189, 2000), Q(23, 5000)
    level, theta = Q(4999, 10000), Q(499_999, 1_000_000)
    kappa, rank = Q(1, 1_000_000), 10
    assert level + (4 * rank + 10) * kappa < theta < Q(1, 2)
    mass, first = Q(7, 2), 2 * rank + 3
    low_tail = 2**7 * mass**first / (factorial(first) * (1 - mass / (first + 1)))
    assert low_tail < Q(19, 10**9)

    bins = 2048
    radius = level / 2
    _, _, one, zero = short_budgets(a, c, Q(61, 10), bins=bins, level=level)
    v_tail = companion_tail(c, 12, step=Q(1, 2000), last=40)
    for cap, b, use_second_moment, margin_min in (
        (16, Q(1, 1650), True, Q(1, 1000)),
        (17, Q(1, 3000), False, Q(2, 1000)),
    ):
        assert kappa < b < c < a < radius < (1 - a) / 3
        base, mark = forward_budgets(a, c, b, level, bins, use_second_moment)
        # The stock integrals are unchanged. The reverse t upper model
        # also sieves the q companion to X^b.
        t_debit = (one + zero) * (level - 2 * c) / (level - 2 * (c + b))
        v_debit = v_tail * (EULER_HI * c / (radius - a - b)
            + 2 * EULER_HI**2 * a * c / (radius - b)**2) / 2
        q_debit = inverse_q(a, c, b, cap, level=level)
        margin = base - mark - t_debit - v_debit - q_debit - 16 * low_tail
        assert margin > margin_min
        for label, value, lower in (
            ("three-colour base", base, True),
            ("half mark", mark, False),
            ("t reverse stock", t_debit, False),
            ("v debit", v_debit, False),
            ("q debit", q_debit, False),
            ("relative Farey tail", low_tail, False),
            ("joint margin", margin, True),
        ):
            print(f"P{cap} {label}: {outward(value, lower=lower)}", flush=True)


if __name__ == "__main__":
    certify()
