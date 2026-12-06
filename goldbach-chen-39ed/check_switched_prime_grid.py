"""Upper rectangular sums for the three-prime switching term in the 39ed window."""

from fractions import Fraction


def ceil_ratio(numerator: int, denominator: int) -> int:
    return (numerator + denominator - 1) // denominator


def grid_indices(divisions: int, cutoff: Fraction) -> tuple[int, int]:
    if divisions % 3 or not 0 < cutoff < Fraction(1, 3):
        raise ValueError("The grid must contain 1/3 and start below it.")
    first = ceil_ratio(divisions * cutoff.numerator, cutoff.denominator) - 1
    third = divisions // 3
    if first <= 0 or third < 3:
        raise ValueError("Positive bin denominators are required.")
    return first, third


def harmonic_bound(divisions: int, cutoff: Fraction, scale: int) -> tuple[int, int]:
    first, third = grid_indices(divisions, cutoff)
    prefix = [0]
    for j in range(1, 2 * third - first):
        prefix.append(prefix[-1] + ceil_ratio(scale, j))
    total, cells = 0, 0
    for i in range(first, third + 1):
        start, stop = third - 1, 2 * third - i - 1
        row_harmonic = prefix[stop] - prefix[start - 1]
        total += ceil_ratio(divisions * row_harmonic, i * (divisions - i - 2))
        cells += stop - start + 1
    return total, cells


def verify_identity(divisions: int, cutoff: Fraction) -> None:
    first, third = grid_indices(divisions, cutoff)
    for i in range(first, third + 1):
        columns = range(third - 1, 2 * third - i)
        width = divisions - i - 2
        direct = sum(Fraction(divisions, 2 * i * j * (width - j)) for j in columns)
        harmonic = Fraction(divisions, i * width) * sum(Fraction(1, j) for j in columns)
        assert direct == harmonic


if __name__ == "__main__":
    scale = 10**18
    for cutoff in (Fraction(1, 11), Fraction(91, 1000)):
        for divisions in (99, 198):
            verify_identity(divisions, cutoff)
        upper, cells = harmonic_bound(33000, cutoff, scale)
        assert upper * 1000 < 550 * scale
        print(f"cutoff={cutoff}, cells={cells}, normalized sorted upper <="
              f" {upper}/{scale} < 550/1000")
