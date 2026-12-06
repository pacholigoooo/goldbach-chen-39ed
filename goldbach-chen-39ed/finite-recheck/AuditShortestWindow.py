"""Verify every optimum on every target and every shorter-window blocker from scratch."""

import bisect
import csv
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys

import numpy as np


ROOT = Path(__file__).resolve().parent


def odd_prime_flags(limit):
    odd = bytearray([1]) * (limit // 2 + 1)
    odd[0] = 0
    for p in range(3, isqrt(limit) + 1, 2):
        if odd[p // 2]:
            i = p * p // 2
            odd[i::p] = bytes((len(odd) - i - 1) // p + 1)
    return np.frombuffer(odd, dtype=np.uint8)


def true_chen(lo, hi, prime):
    """On this mod-six row all companions are coprime to 6. Strip any cube-root factor."""
    assert lo % 6 == hi % 6 == 5
    row = np.arange(lo, hi + 1, 6, dtype=np.int32)
    ok = prime[row // 2].copy()
    mark = np.ones(len(row), dtype=np.int16)
    q = 5
    while q ** 3 <= hi + 2:
        if prime[q // 2]:
            i = (-(lo + 2) * pow(6, -1, q)) % q
            mark[i::q] = q
        q += 2
    marked = np.nonzero(mark != 1)[0]
    quotient = (row[marked] + 2) // mark[marked]
    ok[marked] &= prime[quotient // 2]
    return ok


def verify(case):
    with (ROOT / f"shortest-{case}.tsv").open(encoding="ascii") as f:
        lines = [row for row in csv.reader(f, delimiter="\t")]
    head = lines.pop(0)
    nlo, nhi, ncount, qlo, qhi, qcount, pcount = map(int, head[1:8])
    assert (nhi - nlo) // 6 + 1 == ncount
    plo, phi = nlo - qhi, nhi - qlo
    prime = odd_prime_flags(max(phi + 2, qhi + 8))
    p = true_chen(plo, phi, prime)
    q = true_chen(qlo, qhi + 6, prime)
    right = qlo + 6 * np.flatnonzero(q[:-1] & q[1:]).astype(np.int32)
    assert len(right) == qcount and p.sum() == pcount
    rights = right.tolist()
    spans = {}
    reported = set()
    for i in range(0, len(lines), 2):
        row, ext = lines[i:i + 2]
        assert row[0] == "optimum" and row[9] == "right_at_first" and ext[0] == "extremes"
        k, width, integers, left, last, nright, nequal, nfirst = map(int, row[1:9])
        assert int(ext[1]) == k and integers == width + 1 and last - left == width
        spans[k] = width
        reported.add((k, left))
        subset = right[(right >= left) & (right <= last)]
        assert len(subset) == nright and subset[0] == left and subset[-1] == last
        counts = np.zeros(ncount, dtype=np.uint16)
        for x in subset:
            start = (nlo - int(x) - plo) // 6
            counts += p[start:start + ncount]
        assert counts.min() == k
        extrema = (nlo + 6 * np.flatnonzero(counts == k)).tolist()
        assert extrema == list(map(int, ext[2:])) and len(extrema) == nequal and extrema[0] == nfirst
        first_hits = subset[p[(nfirst - subset - plo) // 6] != 0].tolist()
        assert first_hits == list(map(int, row[10:]))
    next_index = {k: len(rights) - 1 for k in spans}
    equal = set()
    edge_pairs = 0
    tested = 0
    path = ROOT / f"shorter-blockers-{case}.tsv"
    with path.open(encoding="ascii") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            k, first, end, n, value = map(int, row.values())
            start = next_index[k]
            next_index[k] -= 1
            assert start >= 0 and rights[start] == first
            finish = bisect.bisect_left(rights, first + spans[k])
            assert end == rights[finish - 1] and nlo <= n <= nhi and (n - nlo) % 6 == 0
            candidates = right[start:finish]
            exact = int(p[(n - candidates - plo) // 6].sum())
            assert exact == value and exact < k
            if finish < len(rights) and rights[finish] == first + spans[k]:
                edge_pairs += 1
                if exact + int(p[(n - rights[finish] - plo) // 6]) >= k:
                    # The previous deficient target may be repaired by the new endpoint.
                    # Test the whole enlarged interval until another deficient target appears.
                    targets = right[start:finish + 1]
                    for offset in range(0, ncount, 65536):
                        length = min(65536, ncount - offset)
                        counts = np.zeros(length, dtype=np.uint16)
                        for x in targets:
                            pos = (nlo - int(x) - plo) // 6 + offset
                            counts += p[pos:pos + length]
                        if counts.min() < k:
                            break
                    else:
                        equal.add((k, first))
            tested += 1
    assert all(i == -1 for i in next_index.values())
    assert equal == reported
    print(case, "targets", ncount, "right", qcount, "verified_blockers", tested,
          "equal_span_endpoint_pairs", edge_pairs, "optimal_intervals", len(equal),
          "sha256", sha256(path.read_bytes()).hexdigest())


if __name__ == "__main__":
    for name in sys.argv[1:]:
        verify(name)
