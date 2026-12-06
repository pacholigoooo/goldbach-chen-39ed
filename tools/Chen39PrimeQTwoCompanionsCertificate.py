"""Rational certificate for prime q with P2(q+6) and two P15 companions."""
from fractions import Fraction as Q
from math import comb, factorial

from Chen39CofactorP2MomentCertificate import (
    EULER_HI, LEVEL as OLD_LEVEL, ceiling_scaled, check_euler, linear_functions,
    log_interval, marked_integral, packed_threshold,
)
from Chen39DHRLayeredCertificate import OUTPUT_SCALE, RHO_MESH, dickman_lower


LEVEL = Q(2499, 5000)
T_CUTOFF = Q(91, 1000)
COMPANION_CUTOFF = Q(19, 10000)
COMPANION_DEPTH = Q(263, 40)
MARK_TOP = Q(27, 125)
PRODUCT_CAP = Q(2481, 5000)
ORDER = 6
REJECT = 16


def rectangle_convolution(density):
    """Coefficients for pairs of complete right-endpoint density boxes."""
    bits = (sum(density)**2).bit_length() + 1
    # Byte-aligned coefficient blocks make packing and unpacking linear.
    width = (bits + 7) // 8
    base = int.from_bytes(b"".join(c.to_bytes(width, "little") for c in density), "little")
    result = (base**2).to_bytes(width*(2*len(density)-1), "little")
    return [int.from_bytes(result[j:j+width], "little") for j in range(0, len(result), width)]


def mixed_upper(a, c, density_envelope=dickman_lower):
    """Three-color Selberg upper bound using a supplied density lower envelope."""
    rho, prefix = density_envelope()
    mesh, scale = RHO_MESH, OUTPUT_SCALE
    box_pair = rectangle_convolution([0, *rho[1:]])
    mass, first_moment = [0]*len(box_pair), [0]*len(box_pair)
    for i in range(1, len(box_pair)):
        mass[i] = mass[i-1] + box_pair[i]
        first_moment[i] = first_moment[i-1] + (i-1)*box_pair[i]

    def bound(level):
        u = level/(2*a)
        if u <= 1:
            integrated = u
        else:
            i = (u*mesh).__floor__()
            assert i < len(rho)-1
            integrated = Q(prefix[i], mesh*scale) + (u-Q(i, mesh))*Q(rho[i+1], scale)
        candidates = []
        if integrated > 2*c/a:
            candidates.append(EULER_HI/(integrated-2*c/a))

        if u <= 1:
            v = level/(2*c)
            if v <= 1:
                # The full simplex lies under the constant Dickman densities.
                simplex = u*v**2/6
            else:
                i = min((v*mesh).__floor__(), len(box_pair)-1)
                # A rectangle with right-endpoint index sum k has mean
                # coordinate sum (k-1)/mesh. All selected rectangles are inside.
                simplex = (u*Q(mass[i], mesh**2*scale**2)
                           - (c/a)*Q(first_moment[i], mesh**3*scale**2))
            assert simplex > 0
            candidates.append(EULER_HI**3/simplex)
        assert candidates
        return min(candidates)

    return bound


def main_budgets(a, c, small_depth, density_envelope=dickman_lower):
    f, F = linear_functions()
    selberg = mixed_upper(a, c, density_envelope)

    t_depth = (LEVEL-2*small_depth*c)/a
    fl_t, fl_s = f(t_depth), f(small_depth)
    fu_t, fu_s = F(t_depth), F(small_depth)
    baseline = fl_t*fu_s**2 + 2*fu_t*fl_s*fu_s - 2*fu_t*fu_s**2

    # The two companion levels can be different. Reduce the pairs of
    # possible depths to one best product at each sum of their depths.
    small_products = {}
    for i in range(16, 73):
        for j in range(16, i+1):
            total_depth = Q(i+j, 8)
            prod = F(Q(i, 8))*F(Q(j, 8))
            small_products[total_depth] = min(small_products.get(total_depth, prod), prod)

    def upper(level):
        vector = (F((level-c*s)/a)*product for s, product in small_products.items() if c*s < level)
        return min([selberg(level), *vector])

    t_mark = j_upper = 0
    bins = 4096
    step = (Q(1, 3)-a)/bins
    for i in range(bins):
        lo = a+i*step
        hi = lo+step
        t_mark += ceiling_scaled(step*upper(LEVEL-hi)/(2*lo))
        j_upper += ceiling_scaled(step*log_interval(2-3*lo)[1]/(lo*(1-lo)))
    t_debit = Q(t_mark, OUTPUT_SCALE)
    switch_debit = EULER_HI*a*Q(j_upper, OUTPUT_SCALE)/(LEVEL-4*c)
    return baseline, t_debit, switch_debit, upper


def check(density_envelope=dickman_lower):
    check_euler()
    a, c, b, cap = T_CUTOFF, COMPANION_CUTOFF, MARK_TOP, PRODUCT_CAP
    assert c < a < Q(1, 3) < LEVEL
    assert 2*cap+(REJECT-2*ORDER)*c == 1
    assert 2*ORDER <= REJECT and cap < LEVEL and cap < OLD_LEVEL

    baseline, t_debit, switch_debit, upper = main_budgets(a, c, COMPANION_DEPTH, density_envelope)
    discarded = comb(REJECT-1, ORDER-1)*(1-cap/(ORDER*b))**ORDER
    sharp = packed_threshold(REJECT, ORDER, c, b)-discarded
    lower = Q(1, factorial(ORDER))
    for i in range(ORDER):
        lower *= REJECT-1/b-i*(1-c/b)
    assert lower-discarded > 447
    assert sharp > 478

    # The shared convolution helper measures the residual from OLD_LEVEL.
    numerator = marked_integral(lambda d: upper(d+LEVEL-OLD_LEVEL), c, b,
                                ORDER, bins=8564, cutoff=cap)
    both = 2*numerator/447
    margin = baseline-t_debit-switch_debit-both
    print("baseline lower, t mark upper, switched upper, both companion debits:",
          *(float(x) for x in (baseline, t_debit, switch_debit, both)))
    print("certified margin using denominator 447:", float(margin))
    print("certified margin using the exact packing threshold:",
          float(baseline-t_debit-switch_debit-2*numerator/sharp))
    assert baseline > Q(9985, 10000)
    assert t_debit < Q(793, 1000)
    assert switch_debit < Q(181, 1000)
    assert both < Q(25, 1000)
    assert margin > Q(63, 100000)
    assert baseline-t_debit-switch_debit-2*numerator/sharp > Q(229, 100000)
    return baseline, t_debit, switch_debit, both, margin


if __name__ == "__main__":
    check()
