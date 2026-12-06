"""Exact checks of angle examples and local exclusions. No prime search."""
from itertools import combinations


def folded(first, second):
    assert sum(first) == sum(second) == 100
    weights = first + second
    return sum((-1)**k * max(0, 100-sum(part))**2
               for k in range(len(weights)+1) for part in combinations(weights, k))


examples = [
    ([47, 53], [20, 25, 28, 7, 20], 936),
    ([74, 26], [38, 4, 23, 29, 6], -78),
    ([29, 64, 7], [18, 8, 59, 15], 304),
    ([76, 11, 13], [27, 28, 20, 25], -540),
]
for a, b, answer in examples:
    assert folded(a, b) == answer
    print(a, b, answer)

centres = {"A outer": -8, "shared": -2, "B outer": 4}
forced = {71: {"A outer", "B outer"}, 131: {"A outer", "shared"}}
for u in forced:
    excluded = {name for name, h in centres.items()
                if any((5*u+h+1) % p not in {x*x % p for x in range(p)}
                       for p in (5, 7))}
    assert excluded == forced[u]
    print(u, sorted(excluded))
