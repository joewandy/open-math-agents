"""A one-label integration certificate for the full occupied score.

From the project root use bash g41/wide.sh - with this file on stdin.
All contributions to the certified total use integer or rational arithmetic.
The real-valued proposal in gain() only picks an integer witness.
"""

from collections import Counter
from fractions import Fraction as Frac
from itertools import combinations
from math import factorial
from runpy import run_path

import numpy as np

rule = run_path("/src/g41/bias/checks/square_cost.py")
value, scale, density = (rule[k] for k in ("value", "scale", "density"))
Q = 10**7
G = 10**14
scores = {}
for profile in rule["bins"]():
    if 2 <= len(profile) <= 5 and sum(2 * j + 1 for j in profile) > 42:
        key = sum(p * 22**i for i, p in enumerate(profile))
        scores[key] = max(0, value(Counter(profile)) * Q // scale)

s = [20, 40, 60, 80, 90, 99]
a = [-326, -74, -929, -985, -1528, 8341]
b = [190, 410, 642, 778, 649, 3294]


def inner(a, b):
    return sum(
        Frac(i * j * 420, 10**8 * max(u, v)) for u, i in zip(s, a) for v, j in zip(s, b)
    )


w, d, j = inner(a, a), inner(a, b), inner(b, b)
z = Frac(".45")
ell = 2 * z + 2 * (d - 1)
W, L, Z = int(w * Q), int(ell * Q), int(z * Q)
assert Q < W < 2 * Q and 0 < 4 * Z - L < Q and 0 < L < Q
assert 20 * Z == 9 * Q and sum(map(abs, a + b)) < 20000
assert w < Frac("1.001") and j < Frac("1.606") and 1 < d < Frac("1.024")
for arr in (a, b):
    assert sum(Frac(420 * abs(h), 10000 * t) for h, t in zip(arr, s)) < 7
assert Frac(".025") + 2 * Frac(".00008196") + 4 * Frac(max(s), 420) < Frac(".969")
assert Frac(".00008196") + 2 * Frac(max(s), 420) < Frac(".474")


def gain(bounds, f, prime=False):
    """Offer a constant g, then prove a lower bound on the entire rectangle."""
    x, X, y, Y = bounds
    assert np.max(np.abs(bounds)) < 100 * Q
    alpha, beta = (x + X) * (0.5 / Q), (y + Y) * (0.5 / Q)
    inv = 1.0 / (W + Q * alpha * alpha / 3.187)
    lo = (beta * W - alpha * L * 0.5) * inv
    hi = (beta * W + alpha * (2 * Z - 0.5 * L)) * inv
    if prime:
        proposal = hi
    else:
        ratio = np.divide(f / Q, alpha, out=beta.copy(), where=abs(alpha) > 1e-15)
        proposal = np.clip(ratio, np.minimum(lo, hi), np.maximum(lo, hi))
    g = np.rint(np.clip(proposal, -3.0, 3.0) * Q).astype(np.int64)
    assert np.max(np.abs(g)) <= 3 * Q

    # F = A g. The term involving B is smallest at the indicated endpoint.
    B = np.where(g >= 0, y, Y)
    residual = -(g * (2 * B - g) // Q)

    def low(A):
        mn, mx = A * g // Q, -(-A * g // Q)
        p = np.maximum(abs(mn), abs(mx))
        assert p.max() <= 8 * Q
        penalty = -((-p * p) // (Q * 3187 // 1000))
        credit = mn if prime else np.minimum(mn, f)
        return credit + (-L * mx - Q * penalty - W * residual) // (4 * Z)

    # Concavity in A justifies the two endpoint tests. Use g=0 for no gain.
    return np.maximum(0, np.minimum(low(x), low(X)))


def table(r, n, q):
    """Bounds contributed by one subset of a given size and index sum."""
    out = np.zeros((r, 4, n + 1), np.int64)
    mesh = np.arange(n + 1, dtype=np.int64)
    for m in range(r):
        lo, hi = max(0, q - (r - m)), min(q, m)
        for i, c in enumerate((a, b)):
            for t, h in zip(s, c):
                u = (-1) ** m * h * (Q // 10000)

                def shift(v):
                    return u * (n * t - 420 * (mesh + v)).clip(min=0)

                out[m, 2 * i] += shift(hi if u >= 0 else lo) // (n * t)
                out[m, 2 * i + 1] -= -shift(lo if u >= 0 else hi) // (n * t)
    return out


def cells(r, n, q):
    def rec(x, k, mn, left):
        if k == 2:
            rem = np.arange(mn, left // 2 + 1, dtype=np.int64)
            yield np.stack([np.full_like(rem, t) for t in x] + [rem, left - rem])
            return
        for t in range(mn, left // k + 1):
            yield from rec(x + [t], k - 1, t, left - t)

    cache, count = [], 0
    for row in rec([], r, 1, n - q):
        cache.append(row)
        count += row.shape[1]
        if count >= 200000:
            yield np.concatenate(cache, axis=1)
            cache, count = [], 0
    if cache:
        yield np.concatenate(cache, axis=1)


def prove(n, r):
    assert 0 < n <= 50000 and n % 42 == 0 and 2 <= r <= 5
    tab = np.zeros(22**r, dtype=np.int64)
    for k, v in scores.items():
        if k < len(tab):
            tab[k] = v
    total = count = 0
    for q in range(1, r):
        S = table(r, n, q)
        for x in cells(r, n, q):
            count += x.shape[1]
            indices = ((x * 42) // n + 1) // 2
            key = np.sum(indices * 22 ** np.arange(r)[:, None], axis=0)
            f = np.where(x[0] * 42 >= 2 * n, tab[key], 0)
            box = np.broadcast_to(S[0, :, 0, None], (4, len(f))).copy()
            for m in range(1, r):
                for subset in combinations(range(r), m):
                    sub = sum(x[i] for i in subset)
                    if np.min(sub) * 420 < max(s) * n:
                        box += S[m][:, sub]
            cash = gain(box, f)
            assert cash.max() <= 10 * Q
            # Reciprocal density at the barycentre, rounded down throughout.
            vals = cash * r * n // (x[-1] * r + q)
            vals *= G // Q
            mult = rep = 1
            for i in range(r - 1):
                rep = np.where(x[i] == x[i + 1], rep + 1, 1)
                mult *= rep
                vals = vals * r // (r * x[i] + q)
            vals = vals * density(q, r) // (factorial(r - 1) * mult)
            assert vals.max() < 100 * G
            total += sum(map(int, vals))
    return total, count


AA, BB = sum(a) * (Q // 10000), sum(b) * (Q // 10000)
bounds = np.array([[AA], [AA], [BB], [BB]], np.int64)
first = int(gain(bounds, Q // 3, True)[0])
base = (
    Frac("1.01524")
    + Frac("1.00001") * (z - 1) ** 2 / (4 * z)
    + (w * j - d * d) / (4 * z)
)
print("w d j ell", *(round(float(u), 9) for u in [w, d, j, ell]))
print("Base", float(base))
print("Prime gain in units of 10^-7", first)
print("Slots, grid, cells, lower gain in units of 10^-14")
base -= Frac(first, Q)
for r, k in enumerate((1100, 100, 17, 6), 2):
    v, count = prove(42 * k, r)
    base -= Frac(v, G)
    print(r, 42 * k, count, v, flush=True)
allowance = (
    (2 * 4 + 6) * Frac("0.00001")
    + 2 * Frac("0.00002")
    + Frac(4 + 6, Q)
    + Frac("0.00000001")
) / (4 * z)
assert base < Frac(".296175")
assert allowance < Frac(".000101")
assert base + allowance + Frac("1e-12") < Frac(".29628")
print("Before transfer allowance", float(base))
print("With transfer allowance below .29628")
