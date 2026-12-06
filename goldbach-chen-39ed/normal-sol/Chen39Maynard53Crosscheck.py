"""Independent exact checks of the published Type II parameter substitutions."""

from fractions import Fraction as Q
from math import factorial, isqrt


def log_interval(x, terms=32):
    """A pair of rational enclosures for log(x), for x at least one."""
    assert x >= 1
    z = (x - 1) / (x + 1)
    head = 2 * sum(z ** (2 * i + 1) / (2 * i + 1) for i in range(terms))
    tail = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return head, head + tail


def reduced_log_interval(x):
    shifts = 0
    while x > 2:
        x /= 2
        shifts += 1
    small_lo, small_hi = log_interval(x)
    two_lo, two_hi = log_interval(Q(2))
    return small_lo + shifts * two_lo, small_hi + shifts * two_hi


def log_odds_upper(lo, hi):
    return reduced_log_interval(hi * (1 - lo) / (lo * (1 - hi)))[1]


def slacks(theta, tag_low, tag_high, n_low, n_high, epsilon, modulus_exponent):
    delta = theta - Q(1, 2)
    return (
        theta - modulus_exponent,
        4 - 10 * epsilon - 7 * theta - 5 * tag_high,
        n_low - (theta + 2 * delta - tag_low + epsilon),
        1 - theta + tag_low - epsilon - n_high,
    )


def retuned_shells(n_low, n_high, c):
    radius = Q(24999, 100000)
    for i in range(1, 100):
        delta = Q(i, 2000) - Q(1, 100000)
        theta = Q(1, 2) + delta
        top = radius + Q(i, 4000)
        high = Q(9993, 100000) - Q(7, 5) * delta
        low = max(
            Q(1, 2) + 3 * delta - n_low + Q(6, 100000),
            n_high - Q(1, 2) + delta + Q(6, 100000),
            c + Q(1, 10000),
        )
        if high <= low:
            break
        assert c < low < high < radius
        assert top - radius < low
        # Both sloping lines decrease at least 2t if a prime of
        # exponent t is removed from the selected high divisor.
        assert low >= 2 * delta + Q(6, 100000)
        ordinary = 2 * radius + Q(9, 1000000)
        assert ordinary < Q(49999, 100000)
        yield slacks(theta, low, high, n_low, n_high, Q(1, 40000),
            2 * top + Q(9, 1000000))


def p13_geometry():
    beta, c, a, cut = Q(491, 1000), Q(22, 10000), Q(105, 1000), Q(291, 1000)
    terminal_step = (Q(1, 2) - beta) / 32
    terminal = [
        (1 - beta - (i + 1) * terminal_step, 1 - beta - i * terminal_step)
        for i in range(32)
    ]
    z0, z1 = Q(40334, 100000), 1 - a - cut
    width = (z1 - z0) / 512
    triple = []
    for i in range(512):
        lo, hi = z0 + i * width, z0 + (i + 1) * width
        if max(a, 1 - 2 * lo) < min(cut, 1 - hi - cut):
            triple.append((max(lo, 1 - hi, Q(1, 2)), max(hi, 1 - lo)))
    for name, ranges in (("terminal", terminal), ("one marked factor", triple)):
        rows = [row for lo, hi in ranges for row in retuned_shells(lo, hi, c)]
        assert rows
        minima = tuple(min(column) for column in zip(*rows))
        assert minima[0] == Q(1, 1000000)
        assert minima[1] == Q(1, 10000)
        assert min(minima[2:]) >= Q(35, 1000000)
        print(f"P13 {name}: {len(rows)} rows; slacks {minima}")


D = Q(4998, 10000)
TAG_L, TAG_H, EXTRA = Q(61, 1000), Q(80, 1000), Q(3, 1000)
A, C, SMALL = Q(105, 1000), Q(1, 1000), Q(35, 1000)
EULER_HI = Q(17812, 10000)


def check_euler_upper():
    n, units = 10_000, 10**12
    harmonic_hi = Q(sum((units + i - 1) // i for i in range(1, n + 1)), units)
    # H_n - log(n) decreases to the Euler--Mascheroni constant.
    gamma_hi = harmonic_hi - reduced_log_interval(Q(n))[0]
    assert 0 < gamma_hi < 1
    head = term = Q(1)
    for k in range(1, 21):
        term *= gamma_hi / k
        head += term
    tail = term * gamma_hi / 21 / (1 - gamma_hi / 22)
    assert head + tail < EULER_HI


def actual_central_geometry():
    theta = Q(506, 1000)
    real_top = D + 2 * EXTRA + Q(1, 20000)
    passing = slacks(theta, TAG_L, TAG_H, Q(462, 1000), Q(491, 1000),
        Q(1, 10000), real_top)
    assert passing == (Q(3, 20000), Q(57, 1000), Q(49, 10000), Q(639, 10000))
    # At total nominal exponent .506 the same tags require the SW
    # exponent above .4571 in the worst allowed Q_2 box.
    failing_short = slacks(theta, TAG_L, TAG_L, Q(2, 5), Q(2, 5),
        Q(1, 10000), real_top)
    failing_either_side = slacks(theta, TAG_H, TAG_H, Q(2, 5), Q(3, 5),
        Q(1, 10000), real_top)
    assert failing_short[2] < 0 and max(failing_either_side[2:]) < 0
    assert TAG_H + Q(1, 1000) < D / 2 - SMALL
    assert max(SMALL, EXTRA) < TAG_L
    print(f"actual central tail slacks: {passing}")


def sieve_rate(deep, shallow, smallest_radius, largest_radius, companion_cut=C):
    """Outward bounds with the left cutoff factor, if any, divided out."""
    small_mean = shallow * SMALL
    assert smallest_radius > TAG_H + small_mean
    lower, upper = log_interval(TAG_H / TAG_L)
    tagged_lo, tagged_hi = deep * lower, deep * upper
    bonus = (smallest_radius - TAG_H - small_mean) ** (deep - 1) * tagged_lo
    bonus -= (largest_radius + EXTRA - 2 * TAG_L) ** (deep - 1) * tagged_hi ** 2 / 2
    assert bonus > 0
    normal = factorial(deep) * EULER_HI**deep * A * companion_cut**2 / SMALL**shallow
    ordinary_denom = (smallest_radius - small_mean) ** deep
    return normal / ordinary_denom, normal / (ordinary_denom + deep * EXTRA * bonus)


def ordinary_integrated_rate(companion_cut):
    radius = D / 2
    bare = 2 * EULER_HI**2 * A * companion_cut**2 / (SMALL * (radius - SMALL)**2)
    lo, hi = companion_cut / (2 * radius), SMALL / (2 * radius)

    def rational_part(y):
        return 1 / (1 - y) + 1 / (2 * (1 - y)**2)

    integral = log_odds_upper(lo, hi) + rational_part(hi) - rational_part(lo)
    return bare + 6 * EULER_HI**3 * A * companion_cut**2 * integral / radius**3


def right_tail_rates(companion_cut, mark):
    # Use actual box endpoints for the q,u-prime, v=P2 tail. No true
    # left weight is needed for this bound, and any such nonnegative mask
    # reduces the mass. Keep the left low rows in the normalizing unit.
    box_count = 512
    step = (SMALL - companion_cut) / box_count
    old, new = sieve_rate(2, 1, D / 2, D / 2, companion_cut)
    for i in range(box_count):
        lo = companion_cut + i * step
        hi = lo + step
        old_box, new_box = sieve_rate(3, 0, (D - hi) / 2, (D - hi) / 2, companion_cut)
        _, mass = log_interval(hi / lo, terms=8)
        old += old_box * mass
        new += new_box * mass
    assert new < old
    ordinary_integrated = ordinary_integrated_rate(companion_cut)
    split, top = Q(462, 1000), Q(491, 1000)
    whole_new = ordinary_integrated * log_odds_upper(A, split) + new * log_odds_upper(split, top)
    whole_ordinary = ordinary_integrated * log_odds_upper(A, top)
    half_new = ordinary_integrated * (log_odds_upper(A, mark) / 2 + log_odds_upper(mark, split))
    half_new += new * log_odds_upper(split, top)
    assert new < ordinary_integrated
    scaled = 10**12
    print(f"q,u prime and v=P2 at c={companion_cut}, ordinary and enlarged upper rates: "
        f"{(old * scaled).__ceil__()}/{scaled}, {(new * scaled).__ceil__()}/{scaled}")
    print(f"whole central upper, ordinary / enlarged / enlarged with t half mark: "
        f"{(whole_ordinary * scaled).__ceil__()}/{scaled}, "
        f"{(whole_new * scaled).__ceil__()}/{scaled}, {(half_new * scaled).__ceil__()}/{scaled}")
    return whole_new, half_new


def actual_tail_rates():
    ordinary = (Q(500, 1000), Q(478, 1000), Q(493, 1000))
    upgraded = (Q(498, 1000), Q(476, 1000), Q(491, 1000))
    for k, (old_bound, new_bound) in enumerate(zip(ordinary, upgraded)):
        old, new = sieve_rate(3 + k, 2 - k, (D - k * SMALL) / 2, D / 2)
        assert new < new_bound < old < old_bound
        print(f"true left and true right, {k} labels: {float(old):.9f} -> {float(new):.9f}")

    whole, half = right_tail_rates(C, (1 - A) / 3)
    assert whole < Q(2682, 1000000) and half < Q(1863, 1000000)
    p13_whole, p13_half = right_tail_rates(Q(22, 10000), Q(291, 1000))
    assert p13_whole < Q(11130, 1000000) and p13_half < Q(7821, 1000000)


def prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n) + 1))


def actual_right_mask_rectangle():
    """The real shifted mask does not split into one pair of factor weights."""
    x = 10**11
    rows = (183637, 184687)
    columns = (462719, 464819)
    assert all(prime(p) for p in rows + columns)
    assert all(x**462 < r**1000 < x**491 for r in rows)
    for r in rows:
        for s in columns:
            q = r * s - 6
            assert r < s and 5 * x // 6 < q <= 7 * x // 8 and q % 1050 == 647

    first, last = rows[0] * columns[0] - 6, rows[1] * columns[1] - 6
    v_factors = ((1423, 59713513), (85846026649,))
    for q, vf in zip((first, last), v_factors):
        u = (q + 8) // 5
        assert prime(q) and q + 8 == 5 * u and prime(u)
        assert all(prime(p) for p in vf)
        assert q + 2 == vf[0] * (vf[1] if len(vf) == 2 else 1)
    assert not prime(rows[0] * columns[1] - 6)
    assert not prime((rows[1] * columns[0] + 2) // 5)
    print("pure residues and window agree; q,u prime and Omega(v)<=2 mask is (1,0;0,1)")


if __name__ == "__main__":
    check_euler_upper()
    p13_geometry()
    actual_central_geometry()
    actual_tail_rates()
    actual_right_mask_rectangle()
