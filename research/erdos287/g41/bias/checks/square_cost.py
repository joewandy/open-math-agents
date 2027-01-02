"""Exact profile cost for the nonnegative square and the signed credit score.

The profile generator, score coefficients, density, and carry-free convolution
follow g41/credit/checks/price.py. Run inside g41/wide.sh with stdin.
"""

import sys
from collections import Counter
from fractions import Fraction as F
from math import comb, factorial, prod
from pathlib import Path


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


def remaining(step):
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

    residual = F(0)
    for s in bins():
        if len(s) < 4 or sum(2 * j + 1 for j in s) <= 42:
            continue
        c = value(Counter(s))
        if c <= 0:
            continue
        span = grid - step * sum(max(2, 2 * j - 1) for j in s)
        residual += F(c, scale) * mass(s, span, True)
    return residual


def small_profiles(step, L, a):
    # Lower bound on Z for r=2 or 3. The last slot exceeds L throughout.
    # For two slots, Z=min(1,x/L). For three, Z=(min(x,L)+min(y,L)-L)_+/L.
    grid = 42 * step
    unit = 10**14
    u = [(unit + i - 1) // i if i else 0 for i in range(grid + 1)]
    cells = {
        j: range(max(2, 2 * j - 1) * step, (2 * j + 1) * step) for j in range(1, 22)
    }
    v = L.denominator
    z = grid * L.numerator
    h = [min(z, v * i) for i in range(grid + 1)]
    ans = [F(0), F(0), F(0), F(0)]
    for j in range(1, 22):
        for k in range(j, 22):
            for l in (None, *range(k, 22)):
                s = (j, k) if l is None else (j, k, l)
                if (
                    sum(max(2, 2 * m - 1) for m in s) >= 42
                    or sum(2 * m + 1 for m in s) <= 42
                ):
                    continue
                c = value(Counter(s))
                if c <= 0:
                    continue
                assert F(cells[s[-1]].start, grid) > L
                denom = prod(factorial(t) for t in Counter(s).values())
                fixed = c * a.denominator * z * z
                slope = a.numerator * scale
                numer = 0
                for x in cells[j]:
                    if l is None:
                        y = grid - x - 1
                        if y in cells[k]:
                            numer += u[x] * u[y] * max(0, fixed - slope * h[x] ** 2)
                    else:
                        for y in cells[k]:
                            b = grid - x - y - 1
                            val = (u[b] if b in cells[l] else 0) + (
                                u[b - 1] if b - 1 in cells[l] else 0
                            )
                            if val:
                                q = max(0, h[x] + h[y] - z)
                                numer += (
                                    u[x] * u[y] * val * max(0, fixed - slope * q * q)
                                )
                r = len(s)
                ans[r] += F(
                    grid * numer,
                    unit**r * factorial(r - 1) * denom * scale * a.denominator * z * z,
                )
    return ans[2], ans[3]


def up(x, den=10**8):
    return F(-(-x * den // 1), den)


def rootup(x, den=10**9):
    from math import isqrt

    y = F(1 + isqrt((x * den**2) // 1), den)
    assert y * y >= x
    return y


def price(L, a, r):
    small = F(9999, 10000)
    big = F(10001, 10000)
    mlo, mhi = F(99999, 100000), F(100001, 100000)
    tlo = 35 * mlo / 11
    mu = a / L
    nu = 3 * a * a / (4 * L)
    v = mhi - 2 * small * mu + big * (mu**2 + nu / tlo)
    cauchy = (big * mu - mlo + rootup(mhi * v)) / 2
    return up(F(1, 3) - a + big * r + F(1, 10**6) + cauchy)


terms, scale = coeffs()
if __name__ == "__main__":
    step = int(sys.argv[1]) if len(sys.argv) > 1 else 64
    rem = remaining(16)
    print("Remaining factors 4 through 20", float(up(rem)))
    L = F("0.2435")
    assert F("0.025") + 2 * F(".00008196") + 4 * L < F(".9992")
    for a in map(F, sys.argv[2:] or [".245"]):
        r2, r3 = small_profiles(step, L, a)
        r = up(r2 + r3 + rem)
        print(
            "L",
            float(L),
            "a",
            float(a),
            "step",
            step,
            "r2",
            float(up(r2)),
            "r3",
            float(up(r3)),
            "total",
            float(r),
            "Theta",
            float(price(L, a, r)),
            flush=True,
        )
