"""Floating diagnostic only. Price signed corrections with ideal moments."""

import json
import sys
from array import array
from pathlib import Path

import numpy as np
from scipy.sparse import coo_matrix

sys.path.insert(0, "/src/g41/price")
from ideal import law, marks, profiles

src = Path("/src/g41")
kn = list(marks(26, 4))
idx = {q: i for i, q in enumerate(kn)}


def coefs(row, scale):
    return np.array([row.get(",".join(map(str, q)), 0) / scale for q in kn])


G, H, L, B = [
    coefs(json.loads(row), 1e10)
    for row in (src / "pair/switch/polynomials.txt").read_bytes().splitlines()
]
A = coefs(json.loads((src / "direct/checks/marks.json").read_bytes())[-1], 1e8)
ii = array("i")
jj = array("i")
vv = array("d")
f = []
weights = []
for x in [(), *profiles(65, 4)]:
    row = len(weights)
    weights.append(1 if not x else 0.5 * (law(65, x, False) + law(65, x, True)))
    dp = {(): 1}
    for i in x:
        for q, a in tuple(dp.items()):
            p = q + (i,)
            if p in idx:
                dp[p] = dp.get(p, 0) + a
    for q, c in dp.items():
        ii.append(row)
        jj.append(idx[q])
        vv.append(c)
    f.append(len(x) in {2, 3})
m = coo_matrix((vv, (ii, jj)), shape=(len(f), len(kn))).tocsr()
f = np.array(f) * np.maximum(0, m @ A)
w = np.array(weights)
mu = w @ f
print("profiles, columns", m.shape, "total and score", round(w.sum(), 6), round(mu, 6))


def trial(c, keys, eps):
    g = m @ c + eps
    assert g.min() > 0
    v = w / g
    row = m[:, keys]
    normal = (row.T @ row.multiply(v[:, None])).toarray()
    s = row @ np.linalg.lstsq(normal, row.T @ (f * v), rcond=1e-11)[0]
    return (w @ g) * (v @ (f * f)), mu**2 + (w @ g) * (v @ ((f - s) ** 2)) - (
        w @ (f - s)
    ) ** 2


for name, c in (("flat", G * 0), ("joint", G), ("two", H), ("three", L), ("cover", B)):
    if name == "flat":
        c[0] = 1
    for a in (17, 26):
        keys = [j for q, j in idx.items() if not q or max(q) < a]
        for eps in (1e-5, 0.02, 0.10):
            print(
                name,
                a,
                eps,
                "uncentered, signed",
                *(round(float(t), 6) for t in trial(c, keys, eps)),
            )
