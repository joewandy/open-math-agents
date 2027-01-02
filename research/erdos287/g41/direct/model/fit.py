"""Optional floating search for witness.json. The verifier needs no optimizer."""

import json
import math
from runpy import run_path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

c = run_path("/src/g41/direct/model/calibrate.py")
marks, scale = c["MARKS"], c["UNIT"]
lo, hi = c["enclosures"]()


def program(xs, masses):
    triples = [
        (i, j, -v) for j, x in enumerate(xs) for i, v in c["costs"](x).items() if i
    ]
    ii, jj, vv = zip(*triples)
    matrix = coo_matrix(
        (vv, (np.array(ii) - 1, jj)), shape=(len(marks) - 1, len(xs))
    ).tocsc()
    w = np.array([masses[x] / scale for x in xs])
    cfg = dict(
        c=np.ones(len(xs)),
        bounds=np.stack([-0.375 * w, w], 1),
        method="highs",
        options=dict(primal_feasibility_tolerance=1e-9),
    )
    return matrix, w, cfg


keys = [q for q in sorted(hi) if hi[q] >= scale // 10**8 or q in marks]
m, _, cfg = program(keys, hi)
ans = linprog(A_eq=m, b_eq=np.zeros(len(marks) - 1), **cfg)
assert ans.success
coeff = [8] + np.rint(8 * ans.eqlin.marginals).astype(int).tolist()

m, w, cfg = program(c["selected"](lo), lo)
eps = np.array(
    [
        0.245
        * 0.375
        * 9.123
        * math.prod(math.log1p(1 / i) for i in q)
        * float(c["error"](q))
        / c["multiplicity"](q)
        for q in marks[1:]
    ]
)
ans = linprog(A_ub=vstack([m, -m]), b_ub=np.r_[eps, eps], **cfg)
assert ans.success and -ans.fun > 1
rate = c["RATE"]
v = np.rint(ans.x / w * rate).astype(int).clip(-3 * rate // 8, rate).tolist()
code = "".join("+" if a == rate else "-" if a == -3 * rate // 8 else "*" for a in v)
other = [a for a, b in zip(v, code, strict=True) if b == "*"]
print(json.dumps([coeff, code, other], separators=(",", ":")))
