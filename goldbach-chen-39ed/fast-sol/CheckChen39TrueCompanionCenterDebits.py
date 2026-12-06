"""Outward rational checks for the two center charges in the .172 inventory."""

from fractions import Fraction as Q
from math import factorial


LEVEL = Q(".49998")
ETA = Q(".172")
RADIUS = Q(".2499")
GRID = 512
SCALE = 10**18
MAX_RANK = 64
LOW_ROUNDING = Q(".00001")
SAVING = Q(".003390591250")
MARGINS = (
    # xi, log(1/xi) upper, first removed rank, smaller v-factor upper, floor
    (Q(".0000001625"), Q("15.633"), 34, Q(".499985"), Q(".000017")),
    (Q(".000000085"), Q("16.281"), 38, Q(".49990"), Q(".000005")),
    (Q(".000000001"), Q("20.724"), 46, Q(".49988"), Q(".000004")),
)


def ceil(value):
    return -(-value.numerator // value.denominator)


def log_bounds(value, degree=12):
    """Bound log(value) for 1 <= value <= 2, using the positive atanh series."""
    assert 1 <= value <= 2
    ratio = (value - 1) / (value + 1)
    lower = 2 * sum(ratio**(2*j+1) / (2*j+1) for j in range(degree))
    upper = lower + 2 * ratio**(2*degree+1) / ((2*degree+1)*(1-ratio**2))
    return lower, upper


def exp_bounds(value, degree=100):
    """Bound exp(value) for a nonnegative rational below degree+1."""
    assert 0 <= value < degree+1
    lower = sum(value**j / factorial(j) for j in range(degree))
    upper = lower + (value**degree / factorial(degree)) / (1-value/(degree+1))
    return lower, upper


def decimal_tick(value, *, upper):
    scale = 10**12
    scaled = scale * value
    tick = ceil(scaled) if upper else scaled.numerator // scaled.denominator
    return f"{tick // scale}.{tick % scale:012d}"


def log_inv_upper(xi):
    power = 0
    value = 1 / xi
    while value >= 2:
        power += 1
        value /= 2
    return power * log_bounds(Q(2))[1] + log_bounds(value)[1]


def center_charge(xi, log_upper, rank):
    # Round each lower endpoint down to its grid tick. A point on the
    # simplex has sum of ticks at most GRID-1, because xi is positive.
    assert log_inv_upper(xi) < log_upper and xi < Q(1, GRID)
    weights = [ceil(SCALE * (log_upper - 9*log_bounds(Q(2))[0]))]
    weights.extend(ceil(SCALE * log_bounds(Q(j+1, j))[1]) for j in range(1, GRID))
    row = [SCALE] + [0] * (GRID-1)
    total = 0
    for order in range(1, MAX_RANK+1):
        denominator = SCALE * order
        row = [
            (sum(row[j-i]*weights[i] for i in range(j+1)) + denominator-1) // denominator
            for j in range(GRID)
        ]
        if order >= rank-1:
            total += sum(row)
    # Dropping the simplex condition gives an exponential-series tail.
    first_omitted = MAX_RANK+1
    tail = log_upper**first_omitted / factorial(first_omitted)
    tail /= 1-log_upper/(first_omitted+1)
    return 60 * LEVEL * xi * (Q(total, SCALE) + tail)


def revised_margin(xi):
    # The normalized smooth reciprocal distribution has log exponential
    # moment <= 2. The bounds cover its one- and two-copy remainders.
    assert exp_bounds(Q(18))[0] > 5*10**7
    assert exp_bounds(Q(26))[0] > 10**10
    one_tail, two_tail = Q(2, 10**8), Q(1, 10**10)
    shell_width = Q(1, 4000)
    shell_loss = (20*xi + Q(3, 10)*one_tail) / (1-one_tail)
    discount_loss = 3 * shell_loss / shell_width
    assert discount_loss < 1

    two_root_floor = RADIUS**2 / 2 - (RADIUS-ETA+30*xi)**3 / (3*ETA*(1-two_tail))
    assert two_root_floor > Q(".03030")
    gamma_upper = sum(Q(1, j) for j in range(1, 65)) - 6*log_bounds(Q(2))[0]
    assert gamma_upper < Q(".59") and exp_bounds(Q(".59"))[1] < Q("1.81")
    assert Q("1.81") * Q("1.000001") < 60 * Q(".03030")

    # Initial odd depth 25, then two further degrees per block.
    block_error = 2 * 3**8 * Q(4)**25 / factorial(25)
    assert block_error < Q(".000001")
    assert 54*xi + Q(".0000002") < Q(".000009")

    main = Q(".645458154101")
    debits = sum(Q(value) for value in (".238567570119", ".400408873465", ".009365821298"))
    return (1-LOW_ROUNDING)*(main+(1-discount_loss)*SAVING) - (1+LOW_ROUNDING)*debits


def main():
    for xi, log_upper, rank, endpoint, floor in MARGINS:
        raw = revised_margin(xi)
        centers = center_charge(xi, log_upper, rank)
        balanced = (1+LOW_ROUNDING) * log_bounds((1-endpoint)/endpoint)[1]
        final = raw - centers - balanced
        assert final > floor, (xi, rank, final)
        low_rank_cap = 60*LEVEL*xi
        print(
            f"xi={float(xi):.9g}, combined_rank={2*(rank-1)}, endpoint={float(endpoint):.6f}, "
            f"raw>{decimal_tick(raw, upper=False)}, "
            f"rank_cost<{decimal_tick(centers, upper=True)}, "
            f"endpoint_cost<{decimal_tick(balanced, upper=True)}, "
            f"margin>{decimal_tick(final, upper=False)}, "
            f"one_prime_cap<={decimal_tick(low_rank_cap, upper=True)}, "
            f"one_prime_fraction<{decimal_tick(low_rank_cap/raw, upper=True)}"
        )


if __name__ == "__main__":
    main()
