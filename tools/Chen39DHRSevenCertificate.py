"""Outward rational certificate for a two-dimensional DHR Richert budget.

DHR sieve parameters are enclosed by the published Booker--Browning
ancillary table. All comparisons below use integers or Fraction.
"""
from fractions import Fraction


def ceil_div(n, d):
    return -(-n // d)


def dhr_envelopes(mesh=1000, scale=10**14, end=8):
    """Enclose F_2/(8 exp(2 gamma)) and f_2/(8 exp(2 gamma))."""
    assert mesh % 1000 == 0
    alpha_lo, alpha_hi = 5357 * mesh // 1000, 5358 * mesh // 1000
    beta_lo, beta_hi = 4266 * mesh // 1000, 4267 * mesh // 1000
    hi = end * mesh
    base_lo, base_hi = [scale] * (alpha_hi + 1), [scale] * (alpha_hi + 1)
    for i in range(2 * mesh + 1, alpha_hi + 1):
        j = i - 1
        # H' = -2(s-2)^2 H(s-2)/s^3, H(0..2) = 1.
        # The kernel increases for 2 <= s <= 6, while H decreases.
        debit_lo = 2 * (j - 2 * mesh)**2 * base_lo[i - 2 * mesh] // j**3
        debit_hi = ceil_div(2 * (i - 2 * mesh)**2 * base_hi[j - 2 * mesh], i**3)
        base_lo[i] = base_lo[j] - debit_hi
        base_hi[i] = base_hi[j] - debit_lo
        assert 0 < base_lo[i] <= base_hi[i]

    upper_lo, upper_hi = [0] * (hi + 1), [0] * (hi + 1)
    lower_lo, lower_hi = [0] * (hi + 1), [0] * (hi + 1)
    a_lo = scale**2 // base_hi[alpha_lo]
    a_hi = ceil_div(scale**2, base_lo[alpha_hi])
    b_lo = b_hi = 0
    for i in range(1, hi + 1):
        j = i - 1
        if i <= alpha_lo:
            upper_lo[i] = scale**2 * mesh**2 // (base_hi[i] * i**2)
            upper_hi[i] = ceil_div(scale**2 * mesh**2, base_lo[i] * i**2)
        else:
            # A = s^2 F. Start the lower integral at alpha_hi and the
            # upper integral at alpha_lo, using f increasing.
            if j >= alpha_hi:
                a_lo += 2 * j * lower_lo[j - mesh] // mesh**2
            a_hi += ceil_div(2 * i * lower_hi[i - mesh], mesh**2)
            upper_lo[i] = a_lo * mesh**2 // i**2
            upper_hi[i] = ceil_div(a_hi * mesh**2, i**2)

        # B = s^2 f. Start the lower integral at beta_hi and the
        # upper integral at beta_lo, using F decreasing.
        if j >= beta_hi:
            b_lo += 2 * j * upper_lo[i - mesh] // mesh**2
        if j >= beta_lo:
            b_hi += ceil_div(2 * i * upper_hi[j - mesh], mesh**2)
        lower_lo[i] = b_lo * mesh**2 // i**2
        lower_hi[i] = ceil_div(b_hi * mesh**2, i**2)
        assert upper_lo[i] <= upper_hi[i]
        assert lower_lo[i] <= lower_hi[i]
    return upper_lo, upper_hi, lower_lo, lower_hi


def integral_bounds(a, b, upper_lo, upper_hi, mesh, scale):
    """Enclose the marked integral after s = 8 - x/a."""
    lo = 8 - b / a
    assert lo > 1
    begin = (lo * mesh).__floor__()
    debit_lo = debit_hi = 0
    for i in range(begin, 7 * mesh):
        left = max(lo, Fraction(i, mesh))
        right = Fraction(i + 1, mesh)
        w_left = 1 / (8 - left) - a / b
        w_right = 1 / (8 - right) - a / b
        assert 0 <= w_left <= w_right
        dl = (right - left) * w_left * upper_lo[i + 1]
        dh = (right - left) * w_right * upper_hi[i]
        debit_lo += dl.__floor__()
        debit_hi += dh.__ceil__()
    return Fraction(debit_lo, scale), Fraction(debit_hi, scale)


def check_certificate():
    mesh, scale = 1000, 10**14
    a, b = Fraction(49, 800), Fraction(41, 100)
    F_lo, F_hi, f_lo, f_hi = dhr_envelopes(mesh, scale)
    integral_lo, integral_hi = integral_bounds(a, b, F_lo, F_hi, mesh, scale)
    lower_f, upper_f = Fraction(f_lo[-1], scale), Fraction(f_hi[-1], scale)
    eta = 8 - 2 / b
    assert lower_f >= Fraction(3927434031912, scale)
    assert integral_hi <= Fraction(5702879826184, scale)
    assert eta * lower_f - 2 * integral_hi > Fraction(855, 10**5)
    assert 2 / b - 1 + 2 * integral_hi / lower_f < Fraction(6783, 1000)
    print("f2(8) / C in", float(lower_f), float(upper_f))
    print("I / C in", float(integral_lo), float(integral_hi))
    print("threshold upper", float(2 / b - 1 + 2 * integral_hi / lower_f))
    print("normalized margin lower", float(eta * lower_f - 2 * integral_hi))


def check_symmetric_six_obstruction():
    """Finite-box lower bound for the symmetric one-cutoff Richert formula."""
    mesh, scale, grid = 1000, 10**14, 50
    F_lo, _, _, f_hi = dhr_envelopes(mesh, scale, end=12)
    step = mesh // grid
    first = (4266 * grid) // 1000
    minimum = Fraction(100)
    for i in range(first, 12 * grid):
        inverse_integral, count_integral = 0, 0
        # Each box has s in [i/grid,(i+1)/grid] and
        # m in [j/grid,(j+1)/grid], where 1 < m <= s-1.
        for j in range(grid, i + 2 - grid):
            if j > grid:
                fval = F_lo[(i + 2 - j) * step]
                inverse_integral += fval // j
                count_integral += fval
            integral_lo = max(0, inverse_integral - ceil_div(count_integral, j))
            bound = (Fraction(4 * i, j + 1) - 1
                     + Fraction(2 * integral_lo, f_hi[(i + 1) * step]))
            minimum = min(minimum, bound)
    assert minimum > Fraction(65098, 10000)

    # For s >= 12, use F >= 1, f <= 1, and b <= 1/2.
    # The resulting lower bound is 1 + 2 log(s) + 2/s.
    # A direct geometric tail verifies log(12) > 49/20.
    x = Fraction(49, 20)
    term = total = Fraction(1)
    for j in range(1, 17):
        term *= x / j
        total += term
    assert total + (term * x / 17) / (1 - x / 18) < 12
    assert 1 + 2 * x + Fraction(2, 12) > 6
    print("symmetric formula lower bound on compact boxes", float(minimum))
    print("symmetric formula strictly exceeds 6 on s >= 12")


if __name__ == "__main__":
    check_certificate()
    check_symmetric_six_obstruction()
