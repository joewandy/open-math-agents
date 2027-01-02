"""Check a rational pair of factor-profile laws using independent enumeration."""

from fractions import Fraction as Q
from collections import Counter
from math import comb, factorial, prod
from pathlib import Path


def partitions(n, limit=None):
    if n == 0:
        yield ()
        return
    for j in range(min(n, limit or n), 0, -1):
        for rest in partitions(n - j, j):
            yield rest + (j,)


def weight(s):
    return Q(21, prod(j**count * factorial(count) for j, count in Counter(s).items()))


def marks(profile):
    # A product with exponent c has binomial multiplicity when selecting a slots.
    d = {(): 1}
    for j, c in sorted(Counter(profile).items()):
        d = {
            prefix + (j,) * a: v * comb(c, a)
            for prefix, v in d.items()
            for a in range(c + 1)
        }
    return d


def verify():
    profiles = sorted(partitions(21))
    assert len(profiles) == 792 and profiles[-1] == (21,)
    M = len(profiles)
    selected = set()
    weights = [Counter(), Counter()]
    seen = [Counter(), Counter()]
    for row in Path(__file__).with_name("weights.txt").read_text().splitlines():
        key, value = row.split()
        i = int(key)
        assert 0 <= i < 2 * M and i not in selected
        selected.add(i)
        side, k = divmod(i, M)
        s = profiles[k]
        w = Q(value)
        assert w > 0
        weights[side][s] = w
        for u, r in marks(s).items():
            seen[side][u] += w * r
    assert weights[0][(21,)] == 1 and weights[1][(21,)] == 0
    print("positive entries", len(selected), "of", 2 * M, "prime masses", 1, 0)
    assert sum(weight(s) for s in profiles) == 21
    for side, p in enumerate((Q(3, 11), Q(8, 11))):
        cnt = 0
        for j in range(10):
            for q in partitions(j):
                assert seen[side][q] == p * weight(q)
                cnt += 1
        print("state", side, "short tests", cnt, "mass", seen[side][()])
    extra = [q for j in range(10, 21) for q in partitions(j) if len(q) <= 2]
    print("unconditional longer marks", len(extra))
    for q in extra:
        assert seen[0][q] + seen[1][q] == weight(q)
    tested = [q for q in profiles if len(q) <= 3 or min(q) >= 2]
    for q in tested:
        assert weights[0][q] + weights[1][q] == weight(q)
    print("complete profiles incl prime", len(tested), "of", len(profiles))
    # Try one available observation using two different labels from a single group.
    mark = (10,)
    a = seen[0][mark] * Q(11, 3)
    b = seen[1][mark] * Q(11, 8)
    assert 3 * a + 8 * b == 11 * weight(mark)
    print("one part of size ten distinguishes states", a != b)
    if a == b:
        mark = next(q for q in partitions(10) if seen[0][q] * 8 != seen[1][q] * 3)
        a, b = seen[0][mark] * Q(11, 3), seen[1][mark] * Q(11, 8)
    assert a != b
    # For a single part we also know the mixed unconditional first moment.
    if len(mark) == 1:
        excess = (3 * a * a + 8 * b * b) / 11 - weight(mark) ** 2
        assert excess == Q(24, 121) * (a - b) ** 2 > 0
        print("two-label excess in squared prime units", excess)
    print("distinguishing test", mark, "joint size", Q(2 * sum(mark), 21))
    assert Q(20, 21) + Q(25, 1000) < 1
    assert Q(3, 35) < Q(43, 500)
    print("share ceiling at rate 35", Q(3, 35), "target", Q(43, 500))


verify()
