"""Diagnostic fits only. The actual G41 distribution is unknown."""

import sys

sys.path.insert(0, "/src/g41/price")
import json
from array import array
from functools import cache
from math import comb, prod
from pathlib import Path

import numpy as np
from ideal import curves, law, marks, profiles  # noqa: E402
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, vstack

_, _, _, _, _, scale, raw = json.loads(
    Path("/src/g41/direct/checks/marks.json").read_text()
)
c = {
    tuple(map(int, key.split(","))) if key else (): v / scale for key, v in raw.items()
}


@cache
def Afn(x):
    d = {(): 1}
    for i in x:
        for y, z in tuple(d.items()):
            if y + (i,) in prefixes:
                d[y + (i,)] = d.get(y + (i,), 0) + z
    return max(0.0, sum(z * c.get(y, 0.0) for y, z in d.items()))


prefixes = {a[:i] for a in c for i in range(1, len(a) + 1)}


def trial(kind, qmax=4, b=0.474, ext=0):
    n, q, h, cap, steps = 65, 4, 4.22, 4.22, 48
    t, U, L = curves(n, q)

    @cache
    def charge(y):
        if not y:
            return np.ones(1)
        v = np.arange(steps) / steps + y[0]
        a = np.log1p(1 / (steps * v)) / y.count(y[0])
        return np.convolve(a, charge(y[1:]))

    ss = []
    pos = {}
    for x in profiles(n, q):
        v = law(n, x, True)
        pos[x] = len(ss)
        ss.append((v + law(n, x, False)) / 2 if kind == "deficit" else v)
    ii = array("i")
    jj = array("i")
    vv = array("d")
    bd = []
    kept = []
    for z in range(q, qmax + 1):
        for y in marks(int(n * b + 1e-8) - z + ext, z):
            if sum(y) + len(y) + 1 > n * b:
                continue

            w = charge(y)
            off = (np.arange(len(w)) + 0.5 * len(y)) / steps + sum(y)
            lev = n * b - off
            u = w @ (n * np.interp(lev / z, t, U) / lev)
            l = w @ (n * np.interp(lev / z, t, L) / lev)
            row = len(bd)
            for x in profiles(n - sum(y), z, len(y)):
                r = pos.get(tuple(sorted(x + y)))
                if r is None:
                    continue
                coef = prod(comb(x.count(i) + y.count(i), y.count(i)) for i in set(y))
                ii.append(row)
                jj.append(r)
                vv.append(float(coef))
            bd.append((u, l, sum(w)))
            kept.append((z, y))
    A = coo_matrix((vv, (ii, jj)), shape=(len(bd), len(ss))).tocsr()
    u, l, scale = np.array(bd).T
    print(
        "screen",
        n,
        q,
        qmax,
        b,
        h,
        len(bd),
        len(ss),
        len(ii),
        round(sum(ss), 6),
        flush=True,
    )
    test = np.array([0.0] + [Afn(tuple(i for i in x if i < 17)) for x in pos])
    low = test * np.array([True] + [len(x) <= 3 for x in pos])
    vol = np.r_[1.0, ss]
    print(
        "profiles",
        len(vol),
        "total",
        sum(vol),
        "F mass",
        vol @ low,
        vol @ test,
        flush=True,
    )
    if kind == "upper":
        # Minimize cost of an upper estimate on F23 and on all. Primal is unconstrained above.
        X = hstack(
            [np.array([0.0 if y else 1.0 for _, y in kept])[:, None], A], format="csr"
        )
        S = vstack([X, -X], format="csr")
        costs = np.r_[u, -l]
        np.random.default_rng(141)
        # only marks with both costs controlled
        for wt in (low, test):
            fix = np.arange(len(vol))[vol >= 1e-6]
            for k in range(20):
                B = S[:, fix].T.tocsr()
                res = linprog(
                    costs,
                    A_ub=-B,
                    b_ub=-wt[fix],
                    method="highs-ipm",
                    options={
                        "primal_feasibility_tolerance": 1e-9,
                        "dual_feasibility_tolerance": 1e-10,
                    },
                )
                if not res.success:
                    print(res.message)
                    break
                co = res.x[: len(u)] - res.x[len(u) :]
                err = (X.T @ co) - wt
                print(
                    "upper",
                    k,
                    len(fix),
                    res.fun,
                    np.min(err),
                    np.count_nonzero(err < -1e-8),
                    flush=True,
                )
                if min(err) > -1e-8:
                    break
                i = np.flatnonzero(err < -1e-8)
                fix = np.unique(np.r_[fix, i[np.argsort(err[i])[:2000]]])
            if res.success:
                print(
                    "entries",
                    [
                        (v, round(float(k), 6))
                        for v, k in zip(kept, co)
                        if abs(k) > 1e-6
                    ][:12],
                    flush=True,
                )
    elif kind == "deficit":
        from scipy.optimize import minimize

        A2 = hstack(
            [np.array([0.0 if y else 1.0 for _, y in kept])[:, None], A]
        ).tocsr()
        t = 35.083426 / 11
        ok = vol >= 1e-10
        M = A2[:, ok].tocsr()
        mt = M.T.tocsr()
        w = vol[ok]
        sq = (M.multiply(w[None, :]) @ M.T).toarray()
        mean = M @ w
        for profile in (test, low):
            target = profile[ok]
            x = np.zeros(len(u))

            def evalfn(x):
                v = sq @ x
                y = mt @ x - target
                h = 6 - t * (mean @ x)
                k = np.sqrt(h * h + t * (x @ v))
                r = np.sqrt(y * y + eps * eps)
                return 0.5 * (h + k + t * w @ (y + r)), 0.5 * t * (
                    -(1 + h / k) * mean + v / k + M @ (w * (1 + y / r))
                )

            for eps in (2e-3, 3e-5, 1e-7):
                res = minimize(
                    evalfn,
                    x,
                    jac=True,
                    method="L-BFGS-B",
                    options={"ftol": 1e-10, "gtol": 2e-6, "maxiter": 180},
                )
                x = res.x
                print(
                    "ideal",
                    eps,
                    "min",
                    res.fun,
                    "mean",
                    t * mean @ x,
                    "second",
                    t * x @ sq @ x,
                    "error",
                    t * w @ np.maximum(mt @ x - target, 0),
                    "prime",
                    x[0],
                    flush=True,
                )
    else:
        mat = A.multiply(1 / scale[:, None]).tocsr()
        v = np.array([0.0 if y else 1.0 for _, y in kept]) / scale
        X = hstack([np.r_[v, -v][:, None], vstack([mat, -mat])])
        costs = np.r_[u / scale, -l / scale]
        # Test feasibility of a violation; focus on the inequalities at issue.
        chosen = np.flatnonzero(vol >= 1e-8)
        X = vstack([X, test[None, :]], format="csc")[:, chosen]
        costs = np.r_[costs, 0.7]
        r = linprog(
            np.zeros(X.shape[1]),
            A_ub=X,
            b_ub=costs,
            bounds=[(3.41, cap)] + [(0, h * v) for v in vol[chosen[1:]]],
            method="highs-ipm",
            options={
                "primal_feasibility_tolerance": 1e-8,
                "dual_feasibility_tolerance": 1e-8,
            },
        )
        if not r.success:
            print(r.message, flush=True)
            return
        print(
            "prime",
            r.x[0],
            "test all",
            r.x @ test[chosen],
            "test short",
            r.x @ low[chosen],
            "violation",
            max(X @ r.x - costs),
            flush=True,
        )


trial("feasible")
trial("feasible", 15, 0.474, 4)
trial("feasible", 15, 0.51, 4)
trial("upper")
trial("deficit", 4, 0.56, 3)
