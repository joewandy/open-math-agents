"""Optional numerical search, then check the rounded sign envelope separately."""

import json
import sys
from array import array
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

sys.path.insert(0, "/src/g41/price")
from ideal import law, marks

table = json.loads(Path("/src/g41/direct/checks/marks.json").read_bytes())[-1]
keys = {q: i for i, q in enumerate(x for x in marks(33, 4) if len(x) <= 2)}
cf = np.array([table.get(",".join(map(str, q)), 0) / 1e8 for q in keys])


def rows(n=65, lo=4):
    yield ()
    for i in range(lo, min(n, 32) + 1):
        for x in rows(n - i, i):
            yield (i,) + x


def full(n, r, lo=4):
    if r == 1:
        if n >= lo:
            yield (n,)
        return
    for i in range(lo, n // r + 1):
        for x in full(n - i, r - 1, i):
            yield (i,) + x


def vals(x):
    D = {(): 1}
    for i in x:
        for q, v in tuple(D.items()):
            z = q + (i,)
            if z in keys:
                D[z] = D.get(z, 0) + v
    return [(keys[q], h) for q, h in D.items()]


c = np.zeros(len(keys))
for r in (2, 3):
    for j in range(1, r):
        for x in full(65 - j, r):
            a = vals(x)
            sc = max(0, sum(cf[i] * v for i, v in a))
            rate = (-1) ** r * law(65, x, False) * sc
            for i, v in a:
                c[i] += v * rate
print("size", len(keys), "base", c[0], file=sys.stderr)
ii = array("i")
jj = array("i")
vv = array("d")
for u, x in enumerate(rows()):
    for i, v in vals(x):
        ii.append(u)
        jj.append(i)
        vv.append(v)
M = coo_matrix((vv, (ii, jj)), shape=(u + 1, len(keys))).tocsr()
print("matrix", M.shape, M.nnz, file=sys.stderr)
keep = np.arange(0, u + 1, 500)
for step in range(60):
    sub = M[keep]
    res = linprog(
        -c,
        A_ub=vstack([sub, -sub]),
        b_ub=np.ones(2 * len(keep)),
        bounds=[(1, 1)] + [(-2, 2)] * (len(c) - 1),
        method="highs-ds",
    )
    assert res.success
    vv0 = np.abs(M @ res.x)
    ids = np.flatnonzero(vv0 > 1 + 1e-7)
    print(step, len(keep), len(ids), -res.fun, vv0.max(), file=sys.stderr)
    if not len(ids):
        break
    keep = np.union1d(keep, ids[np.argsort(-vv0[ids])[:250]])
print("estimated ratio", 1 + (res.fun / 2.442) ** 2, file=sys.stderr)
assert not len(ids)
print(
    json.dumps(
        {
            ",".join(map(str, q)): round(float(res.x[i]) * 1e7)
            for q, i in keys.items()
            if abs(res.x[i]) > 1e-6
        },
        sort_keys=True,
        indent=2,
    )
)
