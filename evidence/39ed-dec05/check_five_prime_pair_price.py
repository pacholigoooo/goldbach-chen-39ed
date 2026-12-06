"""Upper Darboux sum for a marked pair in Song–Yue's five-prime residual."""

from fractions import Fraction


def price_upper(step=50):
    scale = 10**6
    price_scale = 10**15
    a = 413_610
    theta = 388_300
    least = scale - 2 * a
    greatest = Fraction(4 * a - scale, 3)
    first = least // step * step
    end = (greatest // step + 1) * step
    upper = 0
    boxes = 0
    for u in range(first, end, step):
        for v in range(first, u + 1, step):
            if u + v > a or 2 * u - (v + step) > 3 * a - scale:
                continue
            top = u + v + 2 * step
            if 2 * top < 2 * scale - 3 * a or top <= theta:
                continue
            denominator = 10 * (2 * scale // 5 - theta) * u * v
            numerator = step**2 * (top - theta) * price_scale
            upper += (numerator + denominator - 1) // denominator
            boxes += 1
    return boxes, Fraction(upper, price_scale)


def square_pair_price(step=50):
    scale = 10**6
    currency = 10**16
    a = 413_610
    centre = scale // 5
    width = a - 2 * centre
    least = scale - 2 * a
    greatest = (4 * a - scale) // 3
    first = least // step * step
    end = (greatest // step + 1) * step
    # With x=(u-centre)/width, the coefficient is (7x+1)^2/70.
    sq = {}
    for u in range(first, end, step):
        left = 7 * (u - centre) + width
        right = left + 7 * step
        low = 0 if left <= 0 <= right else min(left**2, right**2)
        sq[u] = low, max(left**2, right**2)
    norm = 280 * width**3
    total = boxes = 0
    for u in sq:
        for v in range(first, u + 1, step):
            top = u + v + 2 * step
            if u + v > a or 2 * u - v - step > 3 * a - scale:
                continue
            if 2 * top < 2 * scale - 3 * a:
                continue
            au = 4 * (v - centre) + u - centre + 5 * step
            av = 4 * (u - centre) + v - centre + 5 * step
            u_min, u_max = sq[u]
            v_min, v_max = sq[v]
            u_term = (u_max if au >= 0 else u_min) * au
            v_term = (v_max if av >= 0 else v_min) * av
            weight_top = norm // 10 + u_term + v_term
            if weight_top <= 0:
                continue
            denominator = norm * u * v * (scale - 2 * min(a, top))
            numerator = currency * step**2 * scale * weight_top
            total += (numerator + denominator - 1) // denominator
            boxes += 1
    return boxes, Fraction(total, currency)


if __name__ == '__main__':
    boxes, price = price_upper()
    lam = Fraction(8639, 50_000)
    loss = 576 * 8 * (price / lam)**2
    assert price < Fraction(88, 100_000)
    assert loss < Fraction(12, 100)
    print('occupied outward-rounded boxes', boxes)
    print('pair harmonic price <=', price, float(price))
    print('relative two-centre false term <=', loss, float(loss))
    boxes, price = square_pair_price()
    loss = 576 * 8 * price**2
    assert loss < Fraction(6, 100)
    print('square-kernel positive boxes', boxes)
    print('price with actual modulus <=', price, float(price))
    print('relative two-centre false term <=', loss, float(loss))
