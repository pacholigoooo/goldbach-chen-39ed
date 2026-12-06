"""Rational certificate for (P_3, P_6) on the named shifts (t, v)."""
from fractions import Fraction as Q
from functools import lru_cache

from Chen39DHRSevenCertificate import ceil_div, dhr_envelopes


EXPONENTS = 10000
LEVEL, COMMON, TOP_T, MARK_T, MARK_V = 4990, 400, 700, 4080, 2470
RHO_MESH, OUTPUT_SCALE = 2000, 10**12


def check_euler_constant():
    """Enclose exp(-2*EulerGamma) without floating-point operations."""
    n = 2**14
    harmonic_lo = sum(OUTPUT_SCALE // j for j in range(1, n + 1))
    harmonic_hi = sum(ceil_div(OUTPUT_SCALE, j) for j in range(1, n + 1))
    log2_lo = 2 * sum(Q(1, (2*j + 1) * 3**(2*j + 1)) for j in range(20))
    log2_hi = log2_lo + Q(2, 41 * 3**41) / (1 - Q(1, 9))
    gamma_lo = Q(harmonic_lo, OUTPUT_SCALE) - 14 * log2_hi - Q(1, n)
    gamma_hi = Q(harmonic_hi, OUTPUT_SCALE) - 14 * log2_lo
    # H_n - log(n+1) <= gamma <= H_n - log n.
    assert gamma_lo > Q(57718, 100000)
    assert gamma_hi < Q(57726, 100000)

    def exp_interval(x):
        term = total = Q(1)
        for j in range(1, 19):
            term *= x / j
            total += term
        return total, total + term * x / 19 / (1 - x/20)

    exp_lo, _ = exp_interval(2 * gamma_lo)
    _, exp_hi = exp_interval(2 * gamma_hi)
    assert Q(1, 1) / exp_hi > Q(315, 1000)
    assert Q(1, 1) / exp_lo < Q(3153, 10000)


def dickman_lower():
    """Right-endpoint lower values of Dickman's rho, scaled by OUTPUT_SCALE."""
    mesh, s = RHO_MESH, OUTPUT_SCALE
    cap = ceil_div(LEVEL * mesh, 2 * COMMON)
    lo, hi = [s] * (cap + 1), [s] * (cap + 1)
    for i in range(mesh + 1, cap + 1):
        # rho'(x) = -rho(x-1)/x. The integrand is nonnegative and decreasing.
        lo[i] = max(0, lo[i-1] - ceil_div(hi[i-1-mesh], i-1))
        hi[i] = hi[i-1] - lo[i-mesh] // i
        assert lo[i] <= hi[i]
    prefix = [0] * (cap + 1)
    for i in range(1, cap + 1):
        prefix[i] = prefix[i-1] + lo[i]
    return lo, prefix


def selberg_upper_bound():
    """Bound the inverse mixed Dickman CDF from above at a rational corner."""
    rho, prefix = dickman_lower()
    mesh, s = RHO_MESH, OUTPUT_SCALE

    @lru_cache(maxsize=None)
    def upper(level, t_cut):
        assert level > 0 and COMMON <= t_cut
        if level <= 2 * COMMON:
            # Both densities equal exp(-gamma) on the whole triangle.
            return ceil_div(s * 1000 * 8 * COMMON * t_cut, 315 * level**2)
        threshold = mesh * level
        max_i = (threshold - 2*t_cut) // (2*COMMON)
        # Include only complete rectangles inside the triangular region.
        rectangles = sum(rho[i] * prefix[(threshold - 2*COMMON*i) // (2*t_cut)]
                         for i in range(1, max_i + 1))
        assert rectangles > 0
        return ceil_div(1000 * s**3 * mesh**2, 315 * rectangles)

    return upper


def check(step=2):
    assert COMMON < TOP_T < MARK_T < LEVEL and COMMON < MARK_V
    assert 2 * MARK_V < LEVEL
    for width in (TOP_T-COMMON, MARK_T-TOP_T, MARK_V-COMMON):
        assert width % step == 0
    check_euler_constant()
    upper = selberg_upper_bound()

    dhr_mesh, dhr_scale = 2000, 10**14
    _, _, f_lo, _ = dhr_envelopes(mesh=dhr_mesh, scale=dhr_scale, end=13)
    assert (LEVEL * dhr_mesh) % COMMON == 0
    f_lower = Q(f_lo[LEVEL * dhr_mesh // COMMON], dhr_scale) * Q(80000, 3153)
    t_gap = sum(ceil_div(TOP_T * step * upper(LEVEL-l-step, l+step), l*l)
                for l in range(COMMON, TOP_T, step))
    baseline = Q(TOP_T, COMMON) * f_lower - Q(t_gap, OUTPUT_SCALE)

    t_mark = sum(ceil_div(step * (MARK_T-l) * upper(LEVEL-l-step, TOP_T), MARK_T * l)
                 for l in range(TOP_T, MARK_T, step))
    t_threshold = 4 - Q(EXPONENTS, MARK_T)
    t_debit = Q(t_mark, OUTPUT_SCALE) / t_threshold

    # Unordered pairs on v. A diagonal bin uses half its ordered mass.
    v_mark = 0
    for i in range(COMMON, MARK_V, step):
        for j in range(COMMON, i+1, step):
            numer = step**2 * (MARK_V-i) * (MARK_V-j) * upper(LEVEL-i-j-2*step, TOP_T)
            denom = MARK_V**2 * i * j * (2 if i == j else 1)
            v_mark += ceil_div(numer, denom)
    threshold = 7 - Q(EXPONENTS, MARK_V)
    max_tag = 1 - Q(COMMON, MARK_V)
    full = threshold // max_tag
    v_threshold = (full * (full-1) * max_tag**2 / 2
                   + full * max_tag * (threshold - full * max_tag))
    assert full == 3 and v_threshold > 3
    v_debit = Q(v_mark, OUTPUT_SCALE) / v_threshold

    margin = baseline - t_debit - v_debit
    assert baseline > Q(98413, 10**5)
    assert t_debit < Q(77198, 10**5)
    assert v_debit < Q(20163, 10**5)
    assert margin > Q(1053, 10**5)
    weak_threshold = threshold * (threshold - max_tag) / 2
    assert weak_threshold == Q(190269, 61009)
    weak_margin = baseline - t_debit - Q(v_mark, OUTPUT_SCALE) / weak_threshold
    assert weak_margin > Q(487, 10**5)
    print("normalized lower baseline:", float(baseline))
    print("single t debit, quadratic v debit:", float(t_debit), float(v_debit))
    print("exact rational verification of margin > 0.01053:", float(margin))
    print("margin with the weaker Lean threshold > 0.00487:", float(weak_margin))


if __name__ == "__main__":
    check()
