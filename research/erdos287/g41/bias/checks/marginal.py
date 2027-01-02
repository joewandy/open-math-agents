"""Compute the retained continuous single-label profile moments by a positive convolution.
No sampling, exponentials or approximate LP assumptions enter these enclosures.
"""

import sys
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import chain
from math import comb, factorial, prod
from pathlib import Path

PRECISION = 10**52
MESH = 84


def low(j):
    return 41 if j == 11 else 2 * max(2, 2 * index(j) - 1)


def high(j):
    return 41 if j == 10 else 2 * (2 * index(j) + 1)


def index(j):
    # Cut the tenth slot at 41/84 for a mark used only by the profile model.
    return j if j <= 10 else j - 1


def bins(first=1, left=MESH):
    for j in range(first, 23):
        if low(j) >= left:
            return
        yield (j,)
        for s in bins(j, left - low(j)):
            yield (j,) + s


def parts(n, first=1):
    if not n:
        yield ()
    for j in range(first, n + 1):
        for t in parts(n - j, j):
            yield (j,) + t


def score_coefficients():
    src = Path("/src/g41/credit/checks/dual.txt")
    kind, case, *raw = src.read_text().splitlines()[1].split()
    assert kind == "dual" and case == "3"
    values = list(map(int, raw))
    qs = list(chain.from_iterable(parts(n) for n in range(11)))
    assert qs[0] == () and len(qs) == 139
    v = [b - a for a, b in zip(values[:139], values[139:278])]
    assert v[0] > 0 and max(map(abs, v)) <= 10**5 * v[0]
    return [(list(Counter(q).items()), c) for q, c in zip(qs, v) if c], 3 * v[0]


TERMS, SCALE = score_coefficients()


def score(cnt):
    return F(sum(c * prod(comb(cnt[j], b) for j, b in q) for q, c in TERMS), SCALE)


def ceildiv(num, den):
    return -(-num // den)


def two_slot(s):
    # Integral is log(u/l) + log((42-l)/(42-u)), l<=x<=u.
    i, j = s
    l = max(low(i), MESH - high(j))
    u = min(high(i), MESH - low(j))
    assert u > l

    def log_ratio(a, b):
        t = F(a - b, a + b)
        assert 0 <= t <= F(1, 3)
        lower = 2 * sum(t**i / i for i in range(1, 121, 2))
        return lower, lower + 2 * t**121 / (121 * (1 - t * t))

    return tuple(
        (a + b) / (1 + (i == j))
        for a, b in zip(log_ratio(u, l), log_ratio(MESH - l, MESH - u), strict=True)
    )


def density_engine(deg, low, high):
    @lru_cache(None)
    def bounds(s):
        return sum(map(low, s)), sum(map(high, s))

    # True cell density g_s(u) = convolution of 1_{[low(j),high(j)]}(x)/x
    # on u=m+(y+1)/2, -1 <= y <= 1. Return polynomial coefs with uniform error,
    # both scaled by PRECISION, on the interior of this cell.
    @lru_cache(None)
    def density(s, m):
        a, b = bounds(s)
        if not a <= m < b:
            return (), 0
        c = [0] * (deg + 1)
        err = 0
        if len(s) == 1:
            c[0] = PRECISION
        else:
            for j, h in Counter(s).items():
                k = s.index(j)
                rest = s[:k] + s[k + 1 :]
                for q in range(m - high(j), m - low(j) + 1):
                    data, e = density(rest, q)
                    if not data:
                        continue
                    left = q == m - high(j)
                    right = q == m - low(j)
                    err += h * e
                    # Integrate from y to 1, from -1 to y, or from -1 to 1.
                    sign = int(right) - int(left)
                    for i, A in enumerate(data, 1):
                        coef = (0 if right else 1) - (0 if left else (-1) ** i)
                        v, r = divmod(h * A, 2 * i)
                        c[0] += coef * v
                        if i <= deg:
                            c[i] += sign * v
                        else:
                            err += abs(sign * v)
                        if r:
                            err += abs(coef) + abs(sign)
        # Divide c(y) by m+1/2+y/2. Account for all recurrence residuals.
        previous = error = 0
        out = []
        for v in c:
            previous, r = divmod(2 * v - previous, 2 * m + 1)
            out.append(previous)
            error += r
        return tuple(out), ceildiv(2 * err + error + abs(out[-1]), 2 * m)

    return density, bounds


def evaluate(deg):
    density, bounds = density_engine(deg, low, high)
    tally = Counter()
    total = [[F(), F()] for _ in range(15)]
    for s in bins():
        if bounds(s)[1] <= MESH:
            continue
        hist = Counter(s)
        val = score(Counter(map(index, s)))
        marked = sum(8 <= j <= 10 for j in s)
        assert marked <= 2
        sign = (-1) ** (len(s) + 1) * (1 - marked)
        reveal = int(marked == 1 and val >= F(4, 25))
        if len(s) == 1:
            assert val == F(1, 3)
        kind = "negative" if val < 0 else "positive" if val > 0 else "zero"
        tally[kind] += 1
        # Evaluate at mesh point 84 from the last cell ending there.
        # At length one this is an interior point. Higher convolutions are continuous.
        poly, e = density(s, MESH - 1)
        mult = prod(factorial(a) for a in hist.values())
        mass = [
            max(F(), F(MESH * (sum(poly) + d * e), PRECISION * mult)) for d in (-1, 1)
        ]
        if len(s) == 1:
            assert mass[0] <= 1 <= mass[1]
            mass = [F(1), F(1)]
        if len(s) == 2:
            a, c = two_slot(s)
            assert mass[0] <= c and mass[1] >= a
            tally["pairs_checked"] += 1
        clip = min(val, 1) if len(s) > 1 else F(0)
        for k, f in enumerate(
            [
                1,
                val,
                max(-val, 0),
                val**2,
                clip,
                clip**2,
                clip**3,
                clip**4,
                abs(clip),
                abs(clip) ** 3,
                max(0, val - 1),
                sign * val,
                reveal,
                reveal * val,
                max(-val - F(3, 25), 0),
            ]
        ):
            total[k][0] += min(f * mass[0], f * mass[1])
            total[k][1] += max(f * mass[0], f * mass[1])
    print(
        "degree",
        deg,
        "profiles including the prime",
        dict(tally),
        "cells",
        density.cache_info().currsize,
        flush=True,
    )
    for name, (x, y) in zip(
        [
            "all",
            "signed",
            "negative",
            "square",
            "clip",
            "clip2",
            "clip3",
            "clip4",
            "absclip",
            "absclip3",
            "overflow",
            "variation",
            "revealed_mass",
            "revealed_score",
            "negative_tail_012",
        ],
        total,
    ):
        print(
            name, x * 10**12 // 1, -((-y) * 10**12 // 1), "units of 10^-12", flush=True
        )
    assert tally == dict(positive=3396, negative=625, zero=34, pairs_checked=11)
    bounds12 = [
        11790649154904,
        999131759155,
        16107062806,
        269153787101,
        665720323663,
        157712331742,
        44204731808,
        13596425319,
        697934449276,
        44418446194,
        78102158,
        31168455399,
        754551546578,
        226871052820,
        213736340,
    ]
    for (x, y), q in zip(total, bounds12, strict=True):
        assert q <= 10**12 * x <= 10**12 * y <= q + 1
    density.cache_clear()
    bounds.cache_clear()
    return total


if __name__ == "__main__":
    assert __debug__
    results = [evaluate(int(a)) for a in (sys.argv[1:] or ["24", "32"])]
    for intervals in zip(*results, strict=True):
        assert max(x for x, _ in intervals) <= min(y for _, y in intervals)
    print("All enclosures passed, including two-slot logarithm checks.")
