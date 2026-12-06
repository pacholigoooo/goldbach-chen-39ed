"""Fixed physical prefixes for the rank-five and rank-nine companion bounds."""

from fractions import Fraction
from math import factorial
from pathlib import Path
import sys

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "normal-sol"))
from CheckChen39TrueQTripleSol import EULER_UPPER, LEVEL, triple_area_lower
from OrderedCompanionCertificate import BUCH, GRID, UNITS, logmass, product_cdf, residual_tail


def prefix_sum_weights(first, stop, step, count):
    """Integrate ordered early prime labels by their sum of lower box edges."""
    cells = [logmass(x, x + step) for x in range(first, stop, step)]
    width = (max(sum(cells) ** count, max(cells)).bit_length() + 7) // 8
    # The sum of all coefficients bounds every coefficient and rules out carries.
    packed = int.from_bytes(b"".join(x.to_bytes(width, "little") for x in cells), "little")
    length = count * (len(cells) - 1) + 1
    data = (packed**count).to_bytes(length * width, "little")
    return [int.from_bytes(data[i:i + width], "little") for i in range(0, len(data), width)]


def fixed_gains(axis, other, bad_rank, prefix_count, step):
    a, b = 640, 2460
    scale = (LEVEL * GRID).__floor__()
    euler = EULER_UPPER**3 * Fraction(a * other * axis, GRID**3)
    arms = []
    for cutoff, multiplicity in ((a, 2), (b, 1)):
        area = triple_area_lower(LEVEL / 2, Fraction(cutoff, GRID),
                                Fraction(other, GRID), LEVEL / 2, 22000)
        arms.append((cutoff, multiplicity, (UNITS * multiplicity * euler / area).__floor__()))
    remaining = bad_rank - prefix_count
    angles = residual_tail(remaining, GRID // axis + 2)
    totals = [0, 0]
    slab_weak = 0
    for y in range(axis + step, min(1600, scale - (prefix_count - 1) * axis), step):
        end = y + step
        last_mass = logmass(y, end)
        weights = prefix_sum_weights(axis, y, step, prefix_count - 1)
        for arm, (cutoff, multiplicity, rate) in enumerate(arms):
            distribution = product_cdf(cutoff, end, other, 3)
            for index, weight in enumerate(weights):
                lower = y + (prefix_count - 1) * axis + index * step
                upper = lower + prefix_count * step
                if upper + remaining * end >= GRID or upper + 18 >= scale:
                    continue
                radius = (scale - upper) // 6 - 3
                probability = int(distribution[min(radius, len(distribution) - 1)])
                if not probability:
                    continue
                angle = angles[(GRID - upper) * BUCH // end]
                inverse = rate * angle * GRID // (UNITS * (GRID - lower))
                numerator = multiplicity * a * axis * UNITS**2
                forward = -(-numerator // (cutoff * y * probability))
                saving = weight * last_mass * max(0, inverse - forward)
                totals[arm] += saving
                if arm == 0 and y >= 610 and end <= 760:
                    slab_weak += saving
    unit = UNITS**(prefix_count + 1) * factorial(prefix_count - 1)
    return [Fraction(total, unit) for total in totals], Fraction(slab_weak, unit)


def lower_at_billionth(value):
    return str((10**9 * value).__floor__()) + " / 1000000000"


if __name__ == "__main__":
    before_prefix = Fraction("-.015703816555")
    center_shape = Fraction(".025726390409")
    outer_shape = Fraction(".026628178495")
    center_coarse, slab = fixed_gains(480, 85, 6, 3, 10)
    center, _ = fixed_gains(480, 85, 6, 3, 5)
    outer, _ = fixed_gains(85, 480, 10, 6, 5)
    shaped = before_prefix + sum(center) + sum(outer) - center_shape - outer_shape
    for name, value in (
        ("center weak arm, third prime in [.061,.076]", slab),
        ("remaining lower bound using this slab", before_prefix + slab),
        ("center weak arm, all retained boxes at .001", center_coarse[0]),
        ("center two arms, three factors at .0005", sum(center)),
        ("outer two arms, six factors at .0005", sum(outer)),
        ("remaining lower bound with both shape constraints", shaped),
    ):
        print(name, lower_at_billionth(value))
    assert before_prefix + slab > Fraction(".0034")
    assert shaped > Fraction(".00213")
