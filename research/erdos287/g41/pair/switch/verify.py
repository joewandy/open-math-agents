"""Two-way partner bounds, using rational enclosures and fixed coefficients."""

import io
import json
from collections import defaultdict
from contextlib import redirect_stdout
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from math import comb, factorial, isqrt, prod
from pathlib import Path
from runpy import run_path

ROOT = Path("/src/g41")
with redirect_stdout(io.StringIO()):
    m = run_path(str(ROOT / "direct/checks/coupled.py"))
N, K, z, level, grid, volume, conv, mult = (
    m[k] for k in ("N", "K", "z", "b", "grid", "S", "conv", "multiplicity")
)
point, profiles, lam_lo, lam_hi = (
    m[k] for k in ("point", "profiles", "lam_lo", "lam_hi")
)
sieve = m["sieve"]
grid_size = 640
U, L = sieve["table"](1, grid_size, 55)
vunit = sieve["SCALE"]
coeff_scale = 10**10
extra = Q(1, 10**6)
assert (N, K, z, level) == (65, 512, 4, Q(".474"))
src = (ROOT / "pair/switch/polynomials.txt").read_bytes()
print("polynomials", sha256(src).hexdigest())
tables = []
for line in src.splitlines():
    raw = json.loads(line, object_pairs_hook=m["unique"])
    coeff = {tuple(map(int, k.split(","))) if k else (): c for k, c in raw.items()}
    assert len(raw) == len(coeff) <= 216 and coeff[()] == coeff_scale
    for q, c in coeff.items():
        assert all(4 <= i <= 25 for i in q) and q == tuple(sorted(q))
        assert sum(q) + len(q) <= 26 and len(q) <= 5
        assert type(c) is int and abs(c) <= coeff_scale
    coeff[()] += int(extra * coeff_scale)
    tables.append(coeff)
print("nonzero terms", list(map(len, tables)))
assert len(tables) == 4
prefix = {q[:i] for a in tables for q in a for i in range(1, len(q) + 1)}


def score(x):
    seen = {(): 1}
    for i in x:
        for q, c in tuple(seen.items()):
            if q + (i,) in prefix:
                seen[q + (i,)] = seen.get(q + (i,), 0) + c
    return [sum(a.get(q, 0) * c for q, c in seen.items()) for a in tables]


def show(name, *vals):
    print(name, "ceil 1e-12", *(-(-k * 10**12 // 1) for k in vals))


@cache
def mark_cost(q, start):
    # Return main term interval, and upper allowances for both signs.
    assert all(i >= start for i in q)
    a = lam_lo * z / start * prod(grid(i)[0] for i in q) / (mult(q) * volume ** len(q))
    b = lam_hi * z / start * prod(grid(i)[1] for i in q) / (mult(q) * volume ** len(q))
    cost = [0, 0]
    for i, w in enumerate(conv(q)):
        index = grid_size * (level * N - Q(sum(q) * K + len(q) + i, K)) // start
        assert index >= grid_size
        assert 0 <= U[index] < 3 * vunit and 0 <= L[index] <= vunit
        cost[0] += w * U[index]
        cost[1] += w * L[index]
    price = lam_hi * z / (start * mult(q) * volume * vunit)
    return a, b, price * cost[0], price * cost[1]


def upper(coeff, start=z):
    base = err = absolute = 0
    for q, c in coeff.items():
        a, b, u, l = mark_cost(q, start)
        base += max(c * a, c * b)
        err += u * c if c >= 0 else -l * c
        absolute += abs(c) * b
    assert absolute < 100
    return base + err + absolute * Q(2, 10**7) + Q(1, 10**8)


def mu_upper(x, j):
    r = len(x)
    p = [1]
    for i in x:
        p.append(0)
        for h in range(len(p) - 1, 0, -1):
            p[h] = (i + 1) * p[h] + i * p[h - 1]
        p[0] *= i + 1
    vol = Q(
        sum((-1) ** i * comb(r, i) * (j - i) ** (r - 1) for i in range(j)),
        factorial(r - 1),
    ) + Q(N, 10**30)
    den = mult(x) * comb(r, j) * prod(i * (i + 1) for i in x)
    return N * vol * p[j] / den


def anchor():
    masks = defaultdict(Q)
    ratio = [Q(), Q(), Q()]
    total = 0
    mn = [10**11] * 4
    fmin = 1
    for r in range(2, 17):
        for j in range(r):
            ordered = 0
            for x in profiles(r, N - j):
                ordered += factorial(r) // mult(x)
                total += 1
                g = score(x)
                mn = [min(i, w) for i, w in zip(mn, g, strict=True)]
                if r > 3:
                    continue
                wt = max(0, Q(point(x), m["unit"]))
                assert wt <= 1
                if r == 2:
                    assert Q(g[-1], coeff_scale) >= wt
                if not wt:
                    continue
                mass = mu_upper(x, j)
                index = min(x[0], 9)
                assert index == 9 or wt <= Q(point((index,)), m["unit"])
                masks[index, r] += wt * mass
                for j0 in (0, r - 1):
                    a = Q(g[j0], coeff_scale)
                    fmin = min(a, fmin)
                    ratio[j0] += wt * wt * mass / a
            expected = comb(N - j - r * z + r - 1, r - 1) if N - j >= r * z else 0
            assert ordered == expected
    print("positivity check", total, mn, "in 1e-10 and min on target", fmin)
    assert total == 101287 and min(mn) > 0 and fmin > Q(1, 10**6)
    return masks, ratio


def cells(masses):
    # Per-cell upper pricing. The final cell groups all larger least factors.
    costs = {}
    for i in range(4, 10):
        if i == 9:
            costs[i] = upper({(): Q(1)}, i)
        else:
            costs[i] = upper({(i,): Q(point((i,)), m["unit"])}, i)
        show(
            "cell %d mass(2), mass(3), short price" % i,
            masses[i, 2],
            masses[i, 3],
            costs[i],
        )

    def price(a, b):
        left = {i: sum(masses[i, r] for r in a) + Q(1, 10**12) for i in costs}
        right = {i: sum(masses[i, r] for r in b) + Q(1, 10**12) for i in costs}
        return sum(
            min(left[i] * costs[j], costs[i] * right[j]) for i in costs for j in costs
        ) + Q(1, 10**9)

    show("cell minima 22,23,33", price([2], [2]), price([2], [3]), price([3], [3]))
    show("cell minima joint", price([2, 3], [2, 3]))


def main():
    masses, ratio = anchor()
    costs = [upper({q: Q(c, coeff_scale) for q, c in a.items()}) for a in tables]
    show("M2, M3 integral", *(sum(masses[i, r] for i in range(4, 10)) for r in (2, 3)))
    cells(masses)
    show("partner price joint, 22, 33, cover2", *costs)
    show("F^2/G integral joint, 22, 33", *ratio)
    guard = Q(1, 10**9)
    a, b, c = (costs[j] * (ratio[j] + guard) + guard for j in range(3))
    d = costs[3] * (sum(masses[i, 3] for i in range(4, 10)) + guard) + guard
    show("separate bounds 22, 23, 33", b, d, c)
    show("joint AM-GM bound", a)
    show("relative joint AM-GM bound", a / (Q("2.44073") * Q(".99999")) ** 2)

    assert a < Q("9.345704")
    assert b < Q("6.812288") and c < Q("2.357375") and d < Q("3.160635")
    assert a / (Q("2.44073") * Q(".99999")) ** 2 < Q("1.568850")


def lower(name, k):
    print(name, "floor 1e-12", k * 10**12 // 1)


def hidden():
    for threshold in (Q(".474"), Q(".4"), Q(17, 65)):
        t = 1 - 2 * threshold
        lo = 2 * sum(t**i / i for i in range(1, 60, 2))
        hi = lo + 2 * t**61 / (61 * (1 - t**2))
        mu = lo - Q(1, 10**10)
        gain = Q(isqrt(mu * (1 + mu) * 10**24 // 1), 10**12) - mu
        assert gain > Q(".234918") and (gain + mu) ** 2 <= mu * (1 + mu)
        a = Q("2.44073")
        b = Q("2.444032")
        m = Q("1.00001")
        floor_t = Q(".99999") ** 2 * ((a + gain) ** 2 - Q(1, 10**100)) / m
        floor_f = ((1 + gain / b) ** 2 - Q(1, 10**100)) / m
        print("hidden threshold", threshold)
        lower("hidden semiprime mass per hit", mu)
        lower("AM-GM product charge in T units", floor_t)
        lower("AM-GM product charge in F units", floor_f)
        assert floor_t > Q("7.1588") and floor_f > Q("1.2014")
        if threshold == Q(".474"):
            cost = (hi + Q(1, 10**8)) * Q("4.22") + Q(1, 10**9)
            show("restricted hidden-hidden square price", cost)
            assert cost < Q(".44")


if __name__ == "__main__":
    main()
    hidden()
