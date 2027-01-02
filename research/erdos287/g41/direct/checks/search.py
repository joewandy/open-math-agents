"""Signed-price pilot. Full profile costs, marginalizing unobserved large factors.

This script uses floating point quadrature and optimization. A returned integer
coefficient table is evaluated separately, including every profile. The ideal
level assigned to a marked box is an assumption, not a placement proof.
"""

import json
import sys
from array import array
from collections import Counter
from functools import cache
from math import comb

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, eye, hstack, vstack

sys.path.insert(0, "/src/g41/price")
from ideal import curves, law, marks, profiles  # noqa: E402


def eligible_mark(y, n, q, level, cap):
    if not y:
        return True
    if y[-1] >= cap or len(y) > 5:
        return False
    hi = [i + 1 for i in reversed(y)]
    if sum(hi) + q > level * n:
        return False
    return True


def direct(rows, n, q, b, steps):
    t, U, L = curves(n, q)

    @cache
    def charge(y):
        if not y:
            return np.ones(1)
        v = np.arange(steps) / steps + y[0]
        a = np.log1p(1 / (steps * v)) / y.count(y[0])
        return np.convolve(a, charge(y[1:]))

    ans = []
    for y in rows:
        weights = charge(y)
        x = (np.arange(len(weights)) + 0.5 * len(y)) / steps + sum(y)
        remaining = n * b - x
        assert np.min(remaining) >= q
        u = weights @ (n * np.interp(remaining / q, t, U) / remaining)
        l = weights @ (n * np.interp(remaining / q, t, L) / remaining)
        ans.append((u, l, sum(weights)))
    return np.asarray(ans).T


def masks(x, rows, max_weight):
    """Enumerate distinct submultisets, with all actual multiplicities."""
    yield 0, 1
    groups = tuple(Counter(x).items())

    def dfs(i, y, w, k):
        for j in range(i, len(groups)):
            p, m = groups[j]
            if p + 1 > w:
                break
            for c in range(1, min(5 - len(y), m, w // (p + 1)) + 1):
                z = y + (p,) * c
                r = rows.get(z)
                if r is None:
                    continue
                mult = k * comb(m, c)
                yield r, mult
                if len(z) < 5 and j + 1 < len(groups):
                    yield from dfs(j + 1, z, w - c * (p + 1), mult)

    yield from dfs(0, (), max_weight, 1)


def fit(n, q, b, h, cap):
    extent = int(n * b) - q
    rows = {
        y: i
        for i, y in enumerate(
            y for y in marks(extent, q) if eligible_mark(y, n, q, b, cap)
        )
    }
    assert rows[()] == 0
    # Project each full profile onto the multiset of factors whose bins can be
    # marked. Unobservable factors remain in the density.
    atoms = Counter()
    count = 0
    for x in profiles(n, q):
        key = tuple(i for i in x if i < cap)
        if not key:
            continue
        value = law(n, x, True)
        atoms[key] += value
        count += 1
    ii, jj, aa = array("i"), array("i"), array("d")
    for k, x in enumerate(atoms):
        for j, m in masks(x, rows, extent):
            ii.append(j)
            jj.append(k)
            aa.append(m)
    print(
        "model",
        n,
        q,
        b,
        h,
        cap,
        "rows",
        len(rows),
        "profiles",
        count,
        "observed",
        len(atoms),
        "nnz",
        len(aa),
        flush=True,
    )
    M = coo_matrix((aa, (ii, jj)), shape=(len(rows), len(atoms))).tocsr()
    U, L, vol = direct(rows, n, q, b, 48)
    # Fix the coefficient of the empty mark to one before solving the dual.
    scale = vol[1:]
    mat = M[1:].multiply(1 / scale[:, None]).tocsr()
    ub = np.r_[U[1:] / scale, -L[1:] / scale]
    A = hstack([vstack([mat, -mat]), -eye(len(ub))], format="csc")
    bounds = [(0, h * v) for v in atoms.values()] + [(0, None)] * len(ub)
    r = linprog(
        np.r_[np.ones(len(atoms)), 1.05 * np.tile(scale, 2)],
        A_ub=A,
        b_ub=ub,
        bounds=bounds,
        method="highs-ipm",
        options={
            "primal_feasibility_tolerance": 1.0e-9,
            "dual_feasibility_tolerance": 1.0e-10,
        },
    )
    if not r.success:
        raise RuntimeError(r.message)
    plus, minus = -r.ineqlin.marginals.reshape(2, -1) / scale
    c = np.r_[1.0, plus - minus]
    # Re-evaluate a rounded candidate, independently of the objective value.
    unit = 10**8
    c = np.rint(c * unit).astype(np.int64)
    err = M.T @ c
    print(
        "opt",
        round(U[0] - r.fun, 9),
        "nonzero",
        np.count_nonzero(c),
        "min score",
        min(err),
        "max",
        max(abs(c)) / unit,
        flush=True,
    )
    for steps in (48, 192):
        U, L, vol = direct(rows, n, q, b, steps)
        mu = (np.where(c > 0, U, L) @ c) / unit
        nu = np.array(list(atoms.values())) @ np.maximum(-err, 0) / unit
        print(
            "replay",
            steps,
            "mu",
            round(mu, 10),
            "nu",
            round(nu, 10),
            "R",
            round(mu + h * nu, 10),
            "abs volume",
            round(vol @ abs(c) / unit, 7),
            "negative keys",
            np.count_nonzero(err < 0),
            flush=True,
        )
    cs = {",".join(map(str, y)): int(c[j]) for y, j in rows.items() if c[j]}
    print(
        "coeff",
        json.dumps([n, q, b, h, cap, unit, cs], separators=(",", ":")),
        flush=True,
    )


fit(65, 4, 0.474, 4.22, 18)
