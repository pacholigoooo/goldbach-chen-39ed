"""Rational upper sum for the two separate linear sieves on 5u-6 and 5u-2."""

from fractions import Fraction as Q


def budget(n=1024):
    level = Q(62, 125)
    cut = level / 8
    top = Q(9, 25)
    step = (top - cut) / n
    # log 3 = 2 atanh(1/2), all omitted Taylor terms are positive.
    log_lower = 2 * sum(Q(1, 2) ** (2 * j + 1) / (2 * j + 1) for j in range(6))
    assert log_lower > Q(1098, 1000)
    upper_at_four = Q(5, 16)
    lower_vector = upper_at_four * (Q(1098, 2000) - upper_at_four)
    units = 10**9
    ceiling_sum = 0
    for i in range(n):
        left = cut + step * i
        right = left + step
        s_upper = (level - left) / (2 * cut)
        s_lower = (level - right) / (2 * cut)
        assert s_lower >= 1
        envelope = (1 + max(Q(0), s_upper - 3) ** 2 / 4) / s_lower
        bound = 2 * step * (1 - left / top) / left * envelope**2
        ceiling_sum += -(-(bound * units).numerator // (bound * units).denominator)
    debit = Q(ceiling_sum, units)
    margin = (9 - 2 / top) * lower_vector - debit
    assert debit < Q(2523, 10000)
    assert margin > Q(22, 10000)
    return ceiling_sum, debit, margin


def upper_numerator(s):
    x = max(Q(0), min(Q(s), Q(4)) - 3)
    # Integral from 0 to x of (t-t²/2+t³/3)*(1/2-t/4+t²/8).
    return 1 + x**2 / 4 - x**3 / 6 + 5*x**4 / 48 - 7*x**5 / 240 + x**6 / 144


def asymmetric(n=512):
    level = Q(62, 125)
    at, av = Q(19, 200), Q(7, 500)
    bt, bv = Q(77, 200), Q(1, 4)
    assert 4 * (at + av) < level
    u4 = upper_numerator(4) / 4
    f4 = Q(1098, 4000)
    lower = u4 * (2*f4 - u4)
    assert u4 >= f4

    def depths(t):
        rem = level - t
        v_level = min(4 * av, rem / 2)
        return ((rem - v_level) / at, v_level / av)

    def marked(a, b):
        step = (b - a) / n
        total = 0
        for i in range(n):
            left, right = a + step*i, a + step*(i+1)
            upper_depths, lower_depths = depths(left), depths(right)
            factor = Q(1)
            for high, low in zip(upper_depths, lower_depths):
                assert high >= low > 0
                factor *= upper_numerator(high) / min(low, Q(4))
            rect = step * (1-left/b) / left * factor * 10**9
            total += -(-rect.numerator // rect.denominator)
        return Q(total, 10**9)

    it, iv = marked(at, bt), marked(av, bv)
    margin = lower - it / (4-1/bt) - iv / (12-1/bv)
    assert margin > Q(1, 1000)
    return it, iv, margin


def three_and_ten(n=2048):
    """Force the named shifts separately, with one fixed level allocation in every bin."""
    level, at, av, bt, bv = Q(62, 125), Q(19, 200), Q(7, 500), Q(77, 200), Q(1, 4)
    assert 4*(at+av) == Q(109, 250) < level
    # Integrate the upper Taylor polynomials of log(1+x) and 1/(2+x)
    # on [0,1]. The odd/even truncations bound both nonnegative factors above.
    integral = sum(Q((-1)**(i+1+j), i * 2**(j+1) * (i+j+1))
                   for i in range(1, 12) for j in range(7))
    at_four = Q(359, 1250)
    assert (1+integral)/4 < at_four
    baseline = at_four * (Q(1098, 2000)-at_four)

    def costs(a, b):
        step = (b-a)/n
        total = 0
        for i in range(n):
            l, h = a+step*i, a+step*(i+1)
            rlo, rhi = level-h, level-l
            vlo, vhi = min(4*av, rlo/2), min(4*av, rhi/2)
            factor = Q(1)
            for slo, shi in [(vlo/av, vhi/av), ((rlo-vlo)/at, (rhi-vhi)/at)]:
                assert shi >= slo > 0
                if slo >= 4:
                    factor *= at_four
                else:
                    x = max(Q(0), min(Q(4), shi)-3)
                    factor *= (1+x**2/4)/slo
            rect = 10**9*step*(1-l/b)/l*factor
            total += -(-rect.numerator // rect.denominator)
        return Q(total, 10**9)

    it, iv = costs(at, bt), costs(av, bv)
    margin = baseline - it/(4-1/bt) - iv/(11-1/bv)
    assert margin > Q(3, 10000)
    return it, iv, margin


if __name__ == "__main__":
    print("upper sum in billionths, marked debit, positive margin:", *budget())
    print("two marked debits and joint P3, P11 margin:", *asymmetric())
    print("two marked debits and joint P3, P10 margin:", *three_and_ten())
