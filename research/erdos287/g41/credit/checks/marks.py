"""Check the factorial moments and the occupancy obstruction using integer arithmetic."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod


def partitions(n, least=1):
    if not n:
        yield ()
    for j in range(least, n + 1):
        for p in partitions(n - j, j):
            yield (j,) + p


def denominator(p):
    return prod(x**k * factorial(k) for x, k in Counter(p).items())


def marks(items, budget):
    if not items:
        yield (), 1
        return
    j, a = items[0]
    for c in range(min(budget // j, a) + 1):
        for rest, multiplicity in marks(items[1:], budget - j * c):
            yield (j,) * c + rest, comb(a, c) * multiplicity


def check(n):
    m, b = n // 2, 474 * n // 1000
    assert n == 2 * m and b <= m - 2
    scale = factorial(m)
    on, off = Counter(), Counter()
    hit = visible = 0
    for t in partitions(m):
        w, r = divmod(scale, denominator(t))
        assert r == 0
        active = (n,) if t == (m,) else t + (m,)
        inactive = t + (m,)
        assert sum(active) == n == sum(inactive)
        assert len(inactive) >= 2
        for u, mult in marks(list(Counter(inactive).items()), b):
            off[u] += w * mult
        if len(t) % 2:
            hit += 2 * w * (len(active) == 1)
            visible += 2 * w * active.count(m)
            for u, mult in marks(list(Counter(active).items()), b):
                on[u] += 2 * w * mult
    assert on == off
    goals = [p for i in range(b + 1) for p in partitions(i)]
    assert len(on) == len(goals)
    for p in goals:
        assert on[p] * denominator(p) == scale
    assert Q(hit, scale) == Q(4, n)
    # After averaging the masks each group is enabled with probability 1/4.
    assert Q(hit, scale) / 4 == Q(1, n)
    actual = Q(visible, scale) / 4 + 3 * (1 + Q(1, m)) / 4
    assert actual == 1 + Q(1, 2 * n) and actual > Q(1, m)
    print(
        "cycles",
        n,
        "budget",
        b,
        "moments per law",
        len(goals),
        "hit multiplier",
        Q(n * hit, scale),
        "half-parts",
        actual,
        "vs",
        Q(1, m),
    )


def masks():
    good = [
        x
        for x in product((0, 1), repeat=11)
        if not any(
            x[i] and x[j] for i in range(11) for j in range(i + 3, min(i + 9, 11))
        )
    ]
    assert max(map(sum, good)) == 3
    triple = [m for m in good if sum(m) == 3]
    assert len(triple) == 11
    assert all(sum(m[i] for m in triple) == 3 for i in range(11))
    assert len(good) == 45
    print("no separation", len(good), "of", 2**11, "maximal triples", len(triple))
    assert Q(11, 12) * Q(3, 11) == Q(1, 4)
    assert Q(11, 4) / 35 < Q(43, 500)
    print("share ceiling in stress law at rate 35", Q(11, 4) / 35)
    print("required", Q(43, 500))


masks()
for n in (40, 44, 48, 52):
    check(n)
