"""Continuum pilot for rounding the signed score. No integer pairs are sampled."""

from collections import Counter
from fractions import Fraction as Q
from math import prod, factorial, comb, log
from functools import lru_cache
from pathlib import Path

import numpy as np


def parts(n, j=1):
    if n == 0:
        yield ()
    for i in range(j, n + 1):
        for p in parts(n - i, i):
            yield (i,) + p


def weights(s):
    return Q(21, prod(j**v * factorial(v) for j, v in Counter(s).items()))


prices = list(
    map(
        int,
        Path("/src/g41/credit/checks/dual.txt").read_text().splitlines()[1].split()[2:],
    )
)
marks = [s for k in range(11) for s in parts(k)]
n = len(marks)
diff = [v - u for u, v in zip(prices[:n], prices[n : 2 * n])]
total = sum(w * weights(p) for w, p in zip(diff, marks))
coeff = [(tuple(Counter(p).items()), float(w / total)) for w, p in zip(diff, marks)]


@lru_cache(None)
def score(parts):
    f = Counter(parts)
    return sum(a * prod(comb(f[i], m) for i, m in q) for q, a in coeff)


def evaluate(a):
    keys, inv = np.unique(a, axis=0, return_inverse=True)
    values = np.array([score(tuple(k for k in row if k <= 10)) for row in keys])
    return values[inv.reshape(-1)]


def pilot(seed, draws):
    rng = np.random.default_rng(seed)
    low = 0.01
    bounds = [low, 0.02, 0.027, 1 / 21]
    base = score(())
    estimates = {
        (method, z): np.array([1.0, base, 0.0, base * base])
        for method in ("ceil", "nearest", "balanced")
        for z in bounds
        if method != "balanced" or z == bounds[-1]
    }
    for m in range(1, 14):
        y = np.exp(log(low) * rng.random((draws, m)))
        z = 1 - y.sum(axis=1)
        keep = z >= np.max(y, axis=1)
        if not keep.any():
            continue
        x = np.sort(np.column_stack([y[keep], z[keep]]), axis=1)
        w = (-log(low)) ** m / (draws * factorial(m) * x[:, -1])
        for method in ("ceil", "nearest", "balanced"):
            if method == "ceil":
                a = np.ceil(x / 0.0474).astype(int)
            if method == "nearest":
                a = np.maximum(1, np.floor(21 * x + 0.5).astype(int))
            if method == "balanced":
                keep = x[:, 0] >= bounds[-1]
                if not keep.any():
                    continue
                x, w = x[keep], w[keep]
                a = np.floor(21 * x).astype(int)
                need = 21 - a.sum(axis=1)
                rank = np.argsort(np.argsort(a - 21 * x, axis=1), axis=1)
                a += rank < need[:, None]
                a.sort(axis=1)
                assert np.all(a.sum(axis=1) == 21) and a.min() >= 1
            f = evaluate(a)
            for cut in bounds:
                if (method, cut) not in estimates:
                    continue
                rate = w * (x[:, 0] >= cut)
                estimates[method, cut] += [
                    rate.sum(),
                    rate @ f,
                    rate @ (-f).clip(0),
                    rate @ (f * f),
                ]
    print("seed", seed, "draws per dimension", draws, "prime", round(base, 7))
    print("rule threshold rough mean negative square (prime-negative)/mean")
    for (method, cut), (rough, mean, neg, square) in estimates.items():
        print(
            method,
            *[
                round(t, 6)
                for t in (cut, rough, mean, neg, square, (base - neg) / mean)
            ],
            flush=True,
        )


for seed in [287, 4101]:
    pilot(seed, 200000)
