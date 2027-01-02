"""Exploratory profile calculations only. No result here is used as a proof."""

from collections import Counter
from itertools import combinations
from math import comb, factorial, prod
from runpy import run_path

import numpy as np
from scipy.integrate import quad
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, vstack
from scipy.stats import qmc

LEVEL = 0.474
CUTS = np.array([0.012, 0.025, 0.055, 0.085, 0.15, 0.2])
SEED = 91


def ramps(x):
    return np.clip((x[..., None] - CUTS) / (LEVEL - 2 * CUTS), 0, 1)


def mean_price():
    # Estimate the integral for primes, pairs and triples, without any shift test.
    def pair(s):
        def f(t):
            return min(1, (t - s) / (LEVEL - 2 * s)) / (t * (1 - t))

        return quad(f, s, 0.5, points=[LEVEL - s])[0]

    mean = 1 + np.array([pair(s) for s in CUTS])
    logrange = np.log(0.526 / CUTS)
    mesh = qmc.Sobol(2, seed=SEED).random_base2(17)
    a, b = (CUTS * np.exp(logrange * mesh[:, :, None])).transpose(1, 0, 2)
    c = 1 - a - b
    gain = sum(np.clip((t - CUTS) / (LEVEL - 2 * CUTS), 0, 1) for t in (a, b, c))
    return mean + (
        logrange**2
        / 2
        * np.where((c >= CUTS) & (c < 0.526), np.maximum(gain - 2, 0), 0)
    ).mean(0)


def charged(h):
    # Integrate by eliminating the largest slot. Omit sizes below .0003.
    logrange = np.log(0.526 / 0.0003)
    mesh = qmc.Sobol(h - 1, seed=SEED).random_base2(17)
    a = 0.0003 * np.exp(logrange * mesh.T)
    x = 1 - a.sum(0)
    keep = (x >= a.max(0)) & (x < 0.526)
    sizes = np.vstack((a[:, keep], x[keep]))
    g = ramps(sizes)
    residual = np.zeros((keep.sum(), len(CUTS)))
    for mask in range(1 << h):
        slots = [i for i in range(h) if mask >> i & 1]
        short = sizes[slots].sum(0) <= LEVEL
        residual -= ((-1) ** len(slots)) * short[:, None] * (1 - g[slots].sum(0))
    weight = logrange ** (h - 1) / (factorial(h - 1) * len(mesh) * sizes[-1])
    return weight @ np.maximum(3.22 * residual, -residual)


def proxy():
    # Test only a finite set of binned short divisor constraints on synthetic masses.
    marginal = run_path("/src/g41/bias/checks/marginal.py")
    sieve = run_path("/src/g41/bias/checks/pivot.py")
    grid = 80
    upper, lower = sieve["table"](1, grid, 140)
    unit = sieve["SCALE"]
    low, high = marginal["low"], marginal["high"]
    dens, bounds = marginal["density_engine"](8, low, high)
    masses = {}
    for s in marginal["bins"]():
        if bounds(s)[1] <= 84:
            continue
        poly, _ = dens(s, 83)
        den = marginal["PRECISION"] * prod(factorial(x) for x in Counter(s).values())
        m = max(0, 84 * sum(poly) / den)
        if m > 1e-10:
            masses[s] = m

    def weight(s):
        if len(s) != 4:
            return 0
        y = np.array([(low(i) + high(i)) / 168 for i in s])
        y += (1 - y.sum()) / 4
        if y[-1] >= 0.462:
            return 0
        return (
            max(0, 0.398 - sum(max(0, LEVEL - a - b) for a, b in combinations(y, 2)))
            / 0.45
        )

    marks = {}
    for j, s in enumerate(masses):

        def add(pos, k, q, count):
            if k > 39:
                return
            if pos == len(runs):
                marks.setdefault(q, {})[j] = count
                return
            i, n = runs[pos]
            for h in range(n + 1):
                add(pos + 1, k + h * high(i), q + (i,) * h, count * comb(n, h))

        runs = list(Counter(s).items())
        add(0, 0, (), 1)
    mat = np.zeros((len(marks), len(masses)))
    for i, r in enumerate(marks.values()):
        for j, count in r.items():
            mat[i, j] = count
    m = np.array(list(masses.values()))
    w = np.array([weight(s) for s in masses])
    mu = mat @ m
    print(
        "bin tests, profiles, approximate grid mass",
        len(marks),
        len(masses),
        f"{w @ m:.6f}",
    )
    for paid in [True, False]:
        hi, lo = [], []
        for q in marks:
            t = 21 * (0.473 - sum(map(high, q)) / 84)
            if not paid:
                hi.append(0)
                lo.append(0)
            elif t < 1:
                hi.append((1 + upper[grid] / unit) / t - 1)
                lo.append(1)
            else:
                hi.append(upper[int(grid * t)] / unit)
                lo.append(lower[int(grid * t)] / unit)
        a = csc_matrix(mat)
        ans = linprog(
            -w,
            A_ub=vstack([a, -a]),
            b_ub=np.r_[mu * hi, mu * lo],
            bounds=np.c_[-m, 3.22 * m],
            method="highs",
        )
        if not ans.success:
            raise RuntimeError(ans.message)
        print(
            "sieve costs included",
            paid,
            "approximate saving before T/11",
            f"{abs(3.22 * (w @ m) + ans.fun):.6f}",
        )


if __name__ == "__main__":
    print(
        "Exploratory floating calculations only. Omit residuals with any size below .0003."
    )
    proxy()
    mean = mean_price()
    rows = [charged(h) for h in range(4, 8)]
    print("s, mean, four-factor cost, sum through four, five, six, seven")
    for row in zip(CUTS, mean, rows[0], mean + rows[0], *rows[1:], strict=True):
        print(*(f"{x:.6f}" for x in row))
