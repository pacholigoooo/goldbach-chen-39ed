"""Upper Riemann sums for prime-product tails in the three-coordinate sieve."""

from fractions import Fraction


def upper_rank_masses(cutoff, mesh=4000, scale=10**16):
    """Bound the ordered-smallest-prime Buchstab integrals by integer recursion."""
    last = -((-mesh) // cutoff)
    max_rank = -((-1) // cutoff) - 1
    previous = [scale * (i >= mesh) for i in range(last + 1)]
    masses = {}
    for rank in range(2, max_rank + 1):
        current = [0] * (last + 1)
        for i in range(2 * mesh + 1, last + 1):
            j = i - mesh - 1
            area = (previous[j + 1] + j - 1) // j
            current[i] = current[i - 1] + area
        masses[rank] = Fraction(current[last], scale)
        previous = current
    return masses


def main():
    masses = upper_rank_masses(Fraction(3, 40))
    at_least_six = sum(masses[rank] for rank in range(6, 14))
    at_least_seven = at_least_six - masses[6]
    assert at_least_six < Fraction("0.055419")
    assert at_least_seven < Fraction("0.004719")
    debit = Fraction(3, 2) * Fraction(14, 10) * (at_least_six + at_least_seven)
    net = Fraction("0.132055041") - debit
    assert net > Fraction("0.00576")
    print(f"sum of rank >= 6 upper bounds: {at_least_six}")
    print(f"sum of rank >= 7 upper bounds: {at_least_seven}")
    print(f"three-coordinate net lower bound: {net}")

    for cutoff, base_lower, switch_upper in [
        (Fraction(".072"), Fraction(".33"), Fraction("1.22")),
        (Fraction(".06"), Fraction(".821"), Fraction(".826")),
    ]:
        masses = upper_rank_masses(cutoff)
        if cutoff == Fraction(".072"):
            tail_upper = 3 * sum(mass for rank, mass in masses.items() if rank >= 6)
        else:
            tail_upper = sum(max(rank - 4, 0) * mass for rank, mass in masses.items())
        net = base_lower - switch_upper * tail_upper
        assert net > (Fraction(".075") if cutoff == Fraction(".072") else Fraction(".01"))
        print(f"cutoff {cutoff}, switched net lower bound: {net}")
        if cutoff == Fraction(".06"):
            assigned_tail = sum(
                sum(mass for rank, mass in masses.items() if rank >= threshold)
                for threshold in (5, 6, 7)
            )
            assigned_net = base_lower - switch_upper * assigned_tail
            print(f"assigned ranks 4, 5, 6 net lower bound: {assigned_net}")
            assert assigned_net > 0


if __name__ == "__main__":
    main()
