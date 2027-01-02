"""Upper and lower sums for the real, nearest-bin signed score. Integer operations."""

from collections import Counter
from fractions import Fraction as F
from math import prod, factorial, comb
from pathlib import Path
import sys


def parts(n, j=1):
    if n == 0:
        yield ()
    for i in range(j, n + 1):
        for p in parts(n - i, i):
            yield (i,) + p


def bins(low=1, left=42):
    for j in range(low, 22):
        cost = max(2, 2 * j - 1)
        if cost >= left:
            break
        yield (j,)
        for s in bins(j, left - cost):
            yield (j,) + s


def coeffs():
    raw = list(
        map(
            int,
            Path("/src/g41/credit/checks/dual.txt")
            .read_text()
            .splitlines()[1]
            .split()[2:],
        )
    )
    qs = [q for n in range(11) for q in parts(n)]
    N = len(qs)
    co = [b - a for a, b in zip(raw[:N], raw[N : 2 * N])]
    assert co[0] > 0 and max(map(abs, co)) <= 10**5 * co[0]
    return [(tuple(Counter(q).items()), c) for c, q in zip(co, qs) if c], 3 * co[0]


def value(cnt):
    return sum(c * prod(comb(cnt[j], i) for j, i in q) for q, c in terms)


def density(m, r):
    # Integer numerator of the density of r independent U(0,1) at integer m.
    return sum((-1) ** j * comb(r, j) * (m - j) ** (r - 1) for j in range(m + 1))


def main(step):
    # x_i * (42*step) is in [a,a+1]. Encode local reciprocals as integers.
    grid = 42 * step
    unit = 10**10
    sizes = {
        j: range(max(2, 2 * j - 1) * step, (2 * j + 1) * step) for j in range(1, 22)
    }
    weights = {
        (j, u): [(unit + a - 1) // a if u else unit // (a + 1) for a in cells]
        for j, cells in sizes.items()
        for u in (False, True)
    }
    volume = {r: [density(i, r) for i in range(1, r)] for r in range(2, 22)}

    # The product coefficient at any degree is at most (2*step*unit)**r.
    # Use sufficiently wide digits so multiplication has no cross-digit carries.
    def mass(s, span, upper):
        r = len(s)
        width = (2 * step * unit).bit_length() * r
        polynomial = 1
        for j in s:
            polynomial *= sum(w << (k * width) for k, w in enumerate(weights[j, upper]))
        mask = (1 << width) - 1
        t = sum(
            ((polynomial >> ((span - i) * width)) & mask) * v
            for i, v in enumerate(volume[r], 1)
            if i <= span
        )
        denom = prod(factorial(c) for c in Counter(s).values())
        return F(grid * t, unit**r * factorial(r - 1) * denom)

    negative, positive, square = [F(0), F(0)], [F(1, 3), F(1, 3)], [F(1, 9), F(1, 9)]
    counts = Counter()
    for s in bins():
        if len(s) < 2 or sum(2 * j + 1 for j in s) <= 42:
            continue
        counts["all"] += 1
        f = F(value(Counter(s)), scale)
        if not f:
            continue
        counts["negative" if f < 0 else "positive"] += 1
        span = grid - step * sum(max(2, 2 * j - 1) for j in s)
        for upper in (False, True):
            w = mass(s, span, upper)
            negative[upper] += max(-f, 0) * w
            positive[upper] += max(f, 0) * w
            square[upper] += f * f * w
    print("grid", grid, "counts", dict(counts))

    def report(name, bounds):
        lo, hi = bounds
        print(name, int(lo * 10**8 // 1), -int(-hi * 10**8 // 1), "in units of 10^-8")

    report("negative", negative)
    report("signed", [positive[0] - negative[1], positive[1] - negative[0]])
    report("square", square)
    if step >= 8:
        assert negative[1] < F(167, 10000)
        assert square[1] < F(271, 1000)
        assert positive[1] - negative[0] < F(1009, 1000)
        assert positive[0] - negative[1] > F(989, 1000)


terms, scale = coeffs()
for step in map(int, sys.argv[1:]):
    main(step)
