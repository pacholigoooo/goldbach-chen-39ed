"""Outward integer certificate for (P4, P4, P8) in the three-color ledger."""

from fractions import Fraction as Q
from functools import cache
from math import factorial
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "normal-sol"))
sys.path.insert(0, str(ROOT.parent / "tools"))
from CheckRatliffOrdinaryShiftSol import (
    buchstab_tail_upper,
    linear_upper_multiplier,
    log_interval,
)
from Chen39CofactorP2MomentCertificate import EULER_LO, EULER_HI, check_euler
from Chen39DHRLayeredCertificate import OUTPUT_SCALE, RHO_MESH, dickman_lower

A, B, C, D = map(Q, (".039", ".225", ".072", ".014"))
LEVEL = Q(".49998")
RADIUS = LEVEL / 2
CENTER_LEVEL, OUTER_LEVEL = Q(".276"), Q(".064")
AREA_MESH = 12000
ANGLE_MESH = 4000
SCALE = 10**12
AREA_SCALE = (AREA_MESH * OUTPUT_SCALE) ** 3


def ceil_div(numerator, denominator):
    return -(-numerator // denominator)


def convolve(first, second, limit):
    """Multiply nonnegative integer polynomials with a certified no-carry packing."""
    maximum = max(first) * max(second) * min(len(first), len(second))
    width = max(1, (maximum.bit_length() + 7) // 8)

    def pack(values):
        return int.from_bytes(b"".join(value.to_bytes(width, "little") for value in values),
                              "little")

    product = pack(first) * pack(second)
    length = len(first) + len(second) - 1
    data = product.to_bytes(width * length, "little")
    return [int.from_bytes(data[i:i + width], "little")
            for i in range(0, width * min(length, limit + 1), width)]


@cache
def density(cutoff):
    rho, _ = dickman_lower()
    limit = int(RADIUS * AREA_MESH)
    out = [0]
    for i in range(1, limit + 1):
        index = (Q(i * RHO_MESH, AREA_MESH) / cutoff).__ceil__()
        out.append(rho[index] if index < len(rho) else 0)
    return out


@cache
def area(first, second, third):
    """Lower box sum for the unnormalized three-dimensional Dickman area."""
    limit = int(RADIUS * AREA_MESH)
    pair = convolve(density(first), density(second), limit)
    distribution = convolve(pair, density(third), limit)
    total = 0
    running = []
    for coefficient in distribution:
        total += coefficient
        running.append(total)
    return running


def fractional_area(other):
    """Lower A(R) summed against the exponential of the activated-mark measure."""
    limit = int(RADIUS * AREA_MESH)
    first, last = int(A * AREA_MESH), int(B * AREA_MESH)
    assert Q(first, AREA_MESH) == A and Q(last, AREA_MESH) == B
    one = [0] * (limit + 1)
    for i in range(first + 1, min(last, limit) + 1):
        one[i] = SCALE // (4 * i)
    area_row = area(RADIUS, A, other)
    terms = [area_row[limit]]
    mass = [SCALE] + [0] * limit
    for count in range(1, limit // (first + 1) + 1):
        mass = [value // (SCALE * count) for value in convolve(mass, one, limit)]
        terms.append(sum(value * area_row[limit - i] for i, value in enumerate(mass)) // SCALE)
    return Q(sum(terms), AREA_SCALE)


def vector_lower():
    depths = ((LEVEL - CENTER_LEVEL - OUTER_LEVEL) / A,
              CENTER_LEVEL / C, OUTER_LEVEL / D)

    def lower(depth):
        return 2 * EULER_LO / depth * log_interval(depth - 1, 18)[0]

    def upper(depth):
        return 2 * EULER_HI / depth * linear_upper_multiplier(depth, 600)[1]

    assert all(3 <= depth <= 5 for depth in depths)
    f, g, h = (lower(depth) for depth in depths)
    F, G, H = (upper(depth) for depth in depths)
    return 4 * (f * G * H + F * g * H + F * G * h - 2 * F * G * H)


def marked_upper(euler_factor):
    first, last = int(A * AREA_MESH), int(B * AREA_MESH)
    row = area(A, C, D)
    total = 0
    for lower in range(first, last):
        radius = int((LEVEL * AREA_MESH - lower - 1) / 2)
        numerator = SCALE * euler_factor.numerator * AREA_SCALE
        denominator = euler_factor.denominator * lower * row[radius]
        total += ceil_div(numerator, denominator)
    return Q(total, SCALE)


@cache
def z_integral_table():
    """Upper integral of (1+log_+(1/u-2))/(u(1-u)) from i/mesh to 1/2."""
    mesh = 60000
    out = [0] * (mesh // 2 + 1)
    for i in range(mesh // 2 - 1, mesh // 6 - 1, -1):
        numerator = SCALE * max(mesh, 4 * mesh - 9 * i)
        out[i] = out[i + 1] + ceil_div(numerator, i * (mesh - i))
    return mesh, out


def large_pack(count, first, mesh):
    """Labeled cube measure divided by count!, with the cells ordered."""
    if count == 0:
        yield 0, first, SCALE
    elif count == 1:
        for i in range(first, mesh // 3 + 1):
            yield i, i, ceil_div(SCALE, i)
    else:
        for i in range(first, mesh // 3 + 1):
            for j in range(i, (mesh - i) // 3 + 1):
                yield i + j, j, ceil_div(SCALE, i * j * (2 if i == j else 1))


def primary_angle_upper():
    """Upper actual rank >=5 angle, retaining the exact positive mark score."""
    mesh = ANGLE_MESH
    first, last = int(A * mesh), int(B * mesh)
    assert Q(first, mesh) == A and Q(last, mesh) == B
    assert 5 * B > 1 and (1 - 3 * A) / B < 4
    mark = [0] * last
    for i in range(first, last):
        mark[i] = ceil_div(SCALE, i)
    table_mesh, table = z_integral_table()
    subtotal = 0
    mass = [SCALE]
    for count in (1, 2, 3):
        mass = [ceil_div(value, SCALE * count) for value in convolve(mass, mark, mesh)]
        for high_sum, beta, high_mass in large_pack(3 - count, last, mesh):
            stop = min(len(mass), mesh - 2 * beta - high_sum)
            for low_sum in range(count * first, stop):
                low_mass = mass[low_sum]
                if not low_mass:
                    continue
                total = mesh - low_sum - high_sum
                index = table_mesh * beta // total
                assert table_mesh // 6 <= index < table_mesh // 2
                numerator = (4 - count) * low_mass * high_mass * mesh * last * table[index]
                denominator = SCALE**2 * total * (last - 3)
                subtotal += ceil_div(numerator, denominator)
    return Q(subtotal, SCALE)


def smooth_angle_upper(rough, largest, rank):
    """Upper angular mass through the specified rank with all factors at most largest."""
    mesh = ANGLE_MESH
    first, last = int(rough * mesh), int(largest * mesh)
    assert Q(first, mesh) == rough and Q(last, mesh) == largest
    label = [0] * last
    for i in range(first, last):
        label[i] = ceil_div(SCALE, i)
    mass = [SCALE]
    total = 0
    for count in range(1, rank):
        mass = [ceil_div(value, SCALE * count) for value in convolve(mass, label, mesh)]
        first_sum = mesh - last - count
        total += sum(mass[first_sum:mesh - first + 1])
    return Q(total, SCALE)


def buchstab_angle_table(minimum, rank, mesh):
    """Upper B_{>=rank} on the grid from the original differential recurrence."""
    size = (mesh / minimum).__ceil__()
    row = [0] * (size + 1)
    for i in range(mesh, 2 * mesh + 1):
        row[i] = SCALE
    for i in range(2 * mesh + 1, size + 1):
        row[i] = row[i - 1] + ceil_div(row[i - mesh], i - mesh - 1)
    for _ in range(2, rank + 1):
        following = [0] * (size + 1)
        for i in range(2 * mesh + 1, size + 1):
            following[i] = following[i - 1] + ceil_div(row[i - mesh], i - mesh - 1)
        row = following
    return row


def outer_four_prefix_upper(cutoff):
    """Upper rank-eight angle when the four smallest factors have product > X^cutoff."""
    mesh, tail_mesh = 2500, 2000
    first, cut = int(D * mesh), int(cutoff * mesh)
    assert Q(first, mesh) == D and Q(cut, mesh) == cutoff
    remainder_table = buchstab_angle_table(D, 4, tail_mesh)
    moments = [[0] * (mesh + 1) for _ in range(4)]
    moments[0][0] = SCALE
    charged = 0
    for last in range(first, mesh // 5 + 1):
        # Include the current cell in the preceding three factors. Descending
        # rank keeps the source row at the preceding value of "last".
        for count in reversed(range(1, 4)):
            for repeated in range(1, count + 1):
                order = count - repeated
                shift = repeated * last
                denominator = last**repeated * factorial(repeated)
                for index in range(order * first, order * (last - 1) + 1):
                    value = moments[order][index]
                    if value:
                        moments[count][index + shift] += ceil_div(value, denominator)
        start = max(3 * first, cut - last - 4)
        stop = min(3 * last, mesh - 5 * last)
        for first_three in range(start, stop + 1):
            low_total = first_three + last
            index = ceil_div(tail_mesh * (mesh - low_total), last)
            numerator = moments[3][first_three] * remainder_table[index] * mesh
            denominator = SCALE * last * (mesh - low_total - 4)
            charged += ceil_div(numerator, denominator)
    return Q(charged, SCALE)


def certify():
    check_euler()
    euler_factor = EULER_HI**3 * A * C * D
    positive = vector_lower()
    marked = marked_upper(euler_factor)
    primary_area = area(RADIUS, C, D)[int(RADIUS * AREA_MESH)]
    primary_tail = euler_factor * primary_angle_upper() / Q(primary_area, AREA_SCALE)
    center_rate = 4 * euler_factor / fractional_area(D)
    center_tail = center_rate * buchstab_tail_upper(C, 5)
    outer_rate = 4 * euler_factor / fractional_area(C)
    outer_tail = outer_rate * buchstab_tail_upper(D, 9)
    net = positive - marked - primary_tail - center_tail - outer_tail
    smooth_center = center_rate * smooth_angle_upper(C, Q(".28"), 4)
    smooth_outer = outer_rate * smooth_angle_upper(D, Q(".21"), 8)
    prefix_outer = outer_rate * outer_four_prefix_upper(Q(".264"))
    shaped_net = net - smooth_center - smooth_outer - prefix_outer
    for name, value, upper in [
        ("fourfold positive", positive, False),
        ("forward marks", marked, True),
        ("primary rank >=5", primary_tail, True),
        ("center rank >=5", center_tail, True),
        ("outer rank >=9", outer_tail, True),
        ("same-weight balance", net, False),
        ("center smooth tail", smooth_center, True),
        ("outer smooth tail", smooth_outer, True),
        ("outer four-tag tail", prefix_outer, True),
        ("same-weight shaped", shaped_net, False),
    ]:
        units = (value * SCALE).__ceil__() if upper else (value * SCALE).__floor__()
        sign = "-" if units < 0 else ""
        whole, fraction = divmod(abs(units), SCALE)
        print(f"{name:<23} {sign}{whole}.{fraction:012}")
    assert net > Q(".02")
    assert shaped_net > Q(".005")


if __name__ == "__main__":
    certify()
