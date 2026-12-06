"""Verify short patterns of genuine right endpoints and their local coverage."""

from argparse import ArgumentParser
from math import gcd, isqrt


def primes_to(limit):
    odd = bytearray([1]) * ((limit + 1) // 2)
    odd[0] = 0
    for p in range(3, isqrt(limit) + 1, 2):
        if odd[p // 2]:
            first = p * p // 2
            odd[first::p] = bytes((len(odd) - 1 - first) // p + 1)
    return odd


def at_most_two(n, primes, flags):
    for p in primes:
        if p * p > n:
            return True
        if n % p == 0:
            return bool(flags[(n // p) // 2])
    return True


def build_bank(top, lower, offsets):
    bound = top + max(offsets) + 9
    flags = primes_to(bound)
    small = [p for p in range(3, isqrt(bound) + 1, 2) if flags[p // 2]]
    centers = sorted({offset + extra for offset in offsets for extra in (0, 6)})
    start = lower + (5 - lower) % 6
    bank = []
    for q in range(start, top + 1, 6):
        if all(flags[(q + i) // 2] for i in centers) and all(
                at_most_two(q + i + 2, small, flags) for i in centers):
            bank.append(q)
    return bank


def show(bank, offsets):
    print("offsets", offsets, "anchors", len(bank))
    if not bank:
        return
    by_row = [sum(gcd((b - q) * (b - q + 2), 210) == 1 for q in bank)
              for b in range(4, 210, 6)]
    anywhere = [sum(gcd((b - q - shift) * (b - q - shift + 2), 210) == 1
                    for q in bank for shift in offsets) for b in range(4, 210, 6)]
    print("anchor_min", min(by_row), "anchor_max", max(by_row),
          "member_min", min(anywhere), "member_max", max(anywhere))
    print("wheel_anchor_counts", by_row)
    print("wheel_member_counts", anywhere)


def main():
    parser = ArgumentParser()
    parser.add_argument("--top", type=int, default=5_000_000)
    parser.add_argument("--lower", type=int, default=100_000)
    parser.add_argument("--patterns", default="0,6/0,6,12/0,30,60/0,210,420")
    parser.add_argument("--save")
    args = parser.parse_args()
    for spec in args.patterns.split("/"):
        offsets = sorted({int(x) for x in spec.split(",")})
        if offsets[0] != 0 or any(x % 6 for x in offsets):
            raise ValueError("offsets must be nonnegative multiples of six including zero")
        bank = build_bank(args.top, args.lower, offsets)
        show(bank, offsets)
        if args.save:
            if "/" in args.patterns:
                raise ValueError("save only one pattern at a time")
            with open(args.save, "w", encoding="ascii") as out:
                for q in bank:
                    print(q, file=out)


if __name__ == "__main__":
    main()
