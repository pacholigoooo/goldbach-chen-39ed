"""Exact upper quadrature for the signed, high-multiplicity rough composite debit."""

from fractions import Fraction as Q

from CheckRoughPrimeMobius import dickman_bounds, outward_decimal


def sorted_product_upper(a, grid=16384, scale=10**24):
    # I_k(a)=D_{k-1}(1/a-1), where u D'_j(u)=D_{j-1}(u-1).
    u = 1/a-1
    limit = (u.numerator*grid+u.denominator-1)//u.denominator
    last = [scale]*(limit+1)
    out = {1: Q(1)}
    for j in range(1, int(u)+1):
        current = [0]*(limit+1)
        for k in range(j*grid+1, limit+1):
            # Upper right endpoint for D and upper left endpoint for 1/u.
            current[k] = current[k-1]+(last[k-grid]+k-2)//(k-1)
        out[j+1] = Q(current[-1], scale)
        last = current
    return out


def fee_record(a, b, sieve, minimum, plus_price, minus_price):
    default = sorted_product_upper(a)
    shoulder = sorted_product_upper(b).get(minimum-1, Q(0)) if b else Q(0)
    tail = sum(m for k, m in default.items() if k >= minimum)
    print(f'a={a}, k>={minimum} angular mass <= {outward_decimal(tail)}, '
          f'extra k={minimum-1} angular mass <= {outward_decimal(shoulder)}')
    mass = tail+shoulder
    plus = sieve+plus_price*mass
    minus = sieve+minus_price*mass
    print(f'combined plus <= {outward_decimal(plus)}, minus <= {outward_decimal(minus)}')
    return plus, minus


def main():
    theta, reverse = Q('.499'), Q('.498')
    a = theta/6
    plus_price, minus_price = 2/reverse, 1/reverse+2
    # The long prime / Vaughan split and the directed G upper.
    cutoff = Q('.26')
    assert 1-cutoff < Q('.75') and cutoff+(1-cutoff)/3 < Q('.507')
    assert cutoff+(1-cutoff)/2 < Q('.64') and 2*Q(1, 3) < Q('.667')
    small = reverse/3
    assert 4*small/(reverse-small) == 2
    g, target_ratio = Q('.13087250'), Q(1, 21)
    rho = dickman_bounds(maximum=6)
    coarse = 2*rho[Q(5)][1]/theta
    assert coarse < Q('.00142223')
    plus, minus = fee_record(a, None, coarse, 8, plus_price, minus_price)
    assert minus < Q('.00163685')
    full_seven = max(plus, minus)
    assert full_seven < Q('.00163728')
    assert full_seven/g < Q('.012511')
    assert (target_ratio-Q('.03')-Q('.012511'))/2 > Q('.00255')
    plus, minus = fee_record(a, Q('.09'), coarse, 8, plus_price, minus_price)
    assert minus < Q('.00486782')
    narrow = max(plus, minus)
    assert narrow < Q('.00487473')
    assert narrow/g < Q('.037248')
    assert (target_ratio-Q('.008')-Q('.037248'))/2 > Q('.00118')
    s = Q(23, 4)
    plus, minus = fee_record(theta/s, None, 2*rho[s-1][1]/theta, 7, plus_price, minus_price)
    assert plus < Q('.007738') and minus < Q('.007728')
    six = max(plus, minus)
    assert six < Q('.007740')
    assert six/g < Q('.05915')
    # V_plus >= 1.15 V_minus gives (V_plus - V_minus)/V_sum >= 3/43.
    assert (Q(3, 43)-Q('.007')-Q('.05915'))/2 > Q('.00180')
    print('directed bounds checked for 2..7, 2..6 plus the narrow seven-factor band, and 2..6')


if __name__ == '__main__':
    main()
