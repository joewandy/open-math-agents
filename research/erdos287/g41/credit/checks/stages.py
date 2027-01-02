"""Exploratory mesh sensitivity. A solver estimate alone is not a certificate."""

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
from collections import Counter
from math import prod, factorial, comb
import sys


def parts(m, a=1):
    if m == 0:
        yield ()
    for j in range(a, m + 1):
        for q in parts(m - j, j):
            yield (j,) + q


def mass(s):
    return n / prod(j**v * factorial(v) for j, v in Counter(s).items())


def column(s, t):
    if not s:
        yield ((), 1)
    else:
        a, c = s[0]
        for i in range(min(c, t // a) + 1):
            for u, w in column(s[1:], t - a * i):
                yield ((a,) * i + u, w * comb(c, i))


def screen(n, wide):
    b = n * 975 // 2000 if wide else n * 474 // 1000
    ps = list(parts(n))
    specs = [s for j in range(b + 1) for s in parts(j)]
    low = len(specs)
    stage = [low]
    for length in (1, 2):
        specs += [s for j in range(b + 1, n) for s in parts(j) if len(s) == length]
        stage.append(len(specs))
    specs += [s for s in ps if len(s) == 2]
    stage.append(len(specs))
    specs += [s for s in ps if len(s) == 3]
    stage.append(len(specs))
    specs += [s for s in ps if len(s) >= 4 and s[0] >= 0.055 * n]
    stage.append(len(specs))
    ind = {p: k for k, p in enumerate(specs)}
    assert len(ind) == len(specs)
    rhs = np.array([mass(p) for p in specs])
    weight = np.array([mass(p) for p in ps])
    data = []
    row = []
    ptr = [0]
    for p in ps:
        for q, f in column(sorted(Counter(p).items()), n):
            if q in ind:
                row.append(ind[q])
                data.append(f)
        ptr.append(len(data))
    matrix = sp.csc_matrix((data, row, ptr), shape=(len(specs), len(ps)), dtype=float)
    assert abs(matrix @ weight - rhs).max() < 1e-7
    # On/off mixture with on probability p. Conditional low marks on each.
    # Above the cutoff require only unconditional marks.
    a = matrix[:low]
    for extra, end in enumerate(stage):
        if wide and extra not in (0, 4, 5):
            continue
        c = matrix[low:end]
        C = sp.bmat(
            [
                [a, None, -sp.csc_matrix(rhs[:low, None])],
                [None, a, sp.csc_matrix(rhs[:low, None])],
                [c, c, sp.csc_matrix((end - low, 1))],
            ],
            format="csc",
        )
        cost = np.zeros(C.shape[1])
        cost[-1] = 1
        bounds = [(0, None)] * len(cost)
        bounds[ps.index((n,))] = (1, 1)
        bounds[len(ps) + ps.index((n,))] = (0, 0)
        bounds[-1] = (0, 1)
        y = np.r_[np.zeros(low), rhs[:end]]
        res = linprog(
            cost,
            A_eq=C,
            b_eq=y,
            bounds=bounds,
            method="highs-ds" if wide else "highs-ipm",
            options={"time_limit": 14} if wide else None,
        )
        if not res.success:
            print("failure", n, extra, res.message, flush=True)
            continue
        err = np.max(abs(C @ res.x - y))
        print(
            "units",
            n,
            "short",
            low,
            "step",
            extra,
            end - low,
            "p",
            round(res.fun, 9),
            "max error",
            format(err, ".3g"),
            flush=True,
        )


wide = sys.argv[1:2] == ["--wide"]
for n in map(int, sys.argv[2 if wide else 1 :]):
    screen(n, wide)
