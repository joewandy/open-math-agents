"""Optional floating search. Only verify.py certifies the supplied polynomials."""

import json
import sys
from array import array
from collections import Counter
from functools import cache
from math import comb, prod
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, eye, hstack, vstack

sys.path.insert(0, "/src/g41/price")
from ideal import curves, law, marks, profiles  # noqa: E402

N, z, level, _, _, unit, raw = json.loads(
    Path("/src/g41/direct/checks/marks.json").read_bytes()
)
cf = {tuple(map(int, v.split(","))) if v else (): c / unit for v, c in raw.items()}


def value(s):
    return max(
        0,
        sum(
            c * prod(comb(s.count(i), f) for i, f in Counter(y).items())
            for y, c in cf.items()
        ),
    )


def profile(r, n=65, m=4):
    if r == 1:
        if n >= m:
            yield (n,)
        return
    for i in range(m, n // r + 1):
        for t in profile(r - 1, n - i, i):
            yield (i,) + t


cells = [
    s for r in (2, 3) for j in range(1, r) for s in profile(r, N - j) if value(s) > 0
]
t, U, L = curves(65, 4)


@cache
def dist(q, n=64):
    if not q:
        return np.ones(1)
    y = q[0]
    lo = np.arange(n) / n + y
    return np.convolve(np.log(1 + 1 / (lo * n)) / q.count(y), dist(q[1:], n))


def observe(s):
    return tuple(i for i in s if i < 26)


def make():
    keys = {}
    costs = []
    for q in marks(26, 4):
        keys[q] = len(keys)
        y = dist(q)
        rem = level - (sum(q) + (np.arange(len(y)) + 0.5 * len(q)) / 64) / N
        hi, lo = [y @ (np.interp(rem * N / z, t, rng) / rem) for rng in (U, L)]
        costs.append((hi, -lo))
    data = [(), *profiles(N, z), *(s for h in range(2, 17) for s in profile(h, N))]
    visible = sorted(set(map(observe, data)))
    ids = {s: i for i, s in enumerate(visible)}
    jj = array("i")
    ii = array("i")
    vv = array("d")
    for row, x in enumerate(visible):
        dp = {(): 1}
        for i in x:
            for q, a in tuple(dp.items()):
                p = q + (i,)
                if p in keys:
                    dp[p] = dp.get(p, 0) + a
        for q, a in dp.items():
            ii.append(row)
            jj.append(keys[q])
            vv.append(float(a))
    X = coo_matrix((vv, (ii, jj)), shape=(len(visible), len(keys))).tocsr()
    C = np.array(costs)
    return keys, X, ids, hstack([X, -X], format="csr"), np.r_[C[:, 0], C[:, 1]]


keys, X, index, A, cost = make()
k = len(keys)
options = {"primal_feasibility_tolerance": 1e-9, "dual_feasibility_tolerance": 1e-9}


def initial(ni, size):
    return np.unique(
        np.r_[
            ni,
            0,
            np.random.default_rng(70).choice(A.shape[0], size=size, replace=False),
        ]
    )


def run(target=0):
    Xt = {}
    for s in cells:
        if target and target != len(s):
            continue
        j = index[observe(s)]
        a = value(s)
        Xt[j] = Xt.get(j, 0) + a * a * law(N, s, True)
    ni = np.array(sorted(Xt))
    y = np.array([Xt[j] for j in ni])
    G = A[ni]
    n = len(ni)
    # auxiliary variables v_s, minimize sum w_s v_s subject v_s >= 2/g - Gs/g²
    cc = np.r_[np.zeros(2 * k), y]
    newG = np.unique(np.round(np.geomspace(0.01, 8, 12), 5))

    def plane(g):
        g = np.broadcast_to(g, (n,))
        return hstack([-G, -eye(n).multiply(g[:, None] ** 2)], format="csr"), -2 * g

    pp = [plane(g) for g in newG]
    active = initial(ni, 1000)
    for _ in range(22):
        active = np.unique(active)
        AA = vstack(
            [hstack([-A[active], coo_matrix((len(active), n))]), *[h[0] for h in pp]],
            format="csr",
        )
        bb = np.concatenate([np.zeros(len(active)), *[h[1] for h in pp]])
        sol = linprog(
            cc,
            A_ub=AA,
            b_ub=bb,
            A_eq=np.r_[cost, np.zeros(n)][None, :],
            b_eq=np.array([1.0]),
            method="highs-ipm",
            options=options,
        )
        assert sol.success
        dev = sol.x[:k] - sol.x[k : 2 * k]
        val = X @ dev
        g = val[ni]
        upper = (y / np.maximum(1e-10, g)).sum()
        if upper - sol.fun < 1e-5 and min(val) >= -1e-7:
            break
        active = np.r_[active, np.argsort(val)[:500]]
        pp.append(plane(np.maximum(g, 1e-5)))
    out = {
        ",".join(map(str, q)): round(10**10 * float(c) / dev[0])
        for q, c in zip(keys, dev)
        if abs(c) > 1e-8
    }
    print(json.dumps(out, separators=(",", ":")), flush=True)
    return ni


ni = run()
run(2)
run(3)
f2 = np.zeros(A.shape[0])
for s in cells:
    if len(s) == 2:
        f2[index[observe(s)]] = value(s)
active = initial(ni, 2500)
for _ in range(24):
    sol = linprog(
        cost, A_ub=-A[active], b_ub=-f2[active], method="highs-ipm", options=options
    )
    assert sol.success
    dev = sol.x[:k] - sol.x[k:]
    val = X @ dev - f2
    if min(val) >= -1e-7:
        break
    active = np.unique(np.r_[active, np.argsort(val)[:1500]])
out = {
    ",".join(map(str, q)): round(10**10 * float(c))
    for q, c in zip(keys, dev)
    if abs(c) > 1e-9
}
print(json.dumps(out, separators=(",", ":")))
