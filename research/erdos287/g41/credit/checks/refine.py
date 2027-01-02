"""Search for dual multipliers. Only dual.py checks the saved ones exactly."""

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
from collections import Counter
from math import prod, factorial, comb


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


def screen(n):
    b = n * 474 // 1000
    ps = list(parts(n))
    specs = [s for j in range(b + 1) for s in parts(j)]
    low = len(specs)
    for extra in range(4):
        loc = list(specs)
        if extra == 1:
            loc += [(10,)]
        if extra == 2:
            loc += [s for s in parts(10) if len(s) <= 2]
        if extra == 3:
            loc += list(parts(10))
        l = len(loc)
        tests = [
            s for j in range(b + 1, n) for s in parts(j) if len(s) <= 2 and s not in loc
        ]
        tests += [
            s
            for s in ps
            if len(s) == 2 or len(s) == 3 or len(s) >= 4 and s[0] * 1000 >= 55 * n
        ]
        loc += tests
        ind = {p: k for k, p in enumerate(loc)}
        assert len(ind) == len(loc)
        rhs = np.array([mass(p) for p in loc])
        data = []
        row = []
        ptr = [0]
        for p in ps:
            for q, f in column(sorted(Counter(p).items()), n):
                if q in ind:
                    row.append(ind[q])
                    data.append(f)
            ptr.append(len(data))
        matrix = sp.csc_matrix((data, row, ptr), shape=(len(loc), len(ps)), dtype=float)
        a, c = matrix[:l], matrix[l:]
        C = sp.bmat(
            [
                [a, None, -sp.csc_matrix(rhs[:l, None])],
                [None, a, sp.csc_matrix(rhs[:l, None])],
                [c, c, sp.csc_matrix((len(tests), 1))],
            ],
            format="csc",
        )
        cost = np.zeros(C.shape[1])
        cost[-1] = 1
        bounds = [(0, None)] * len(cost)
        bounds[ps.index((n,))] = (1, 1)
        bounds[len(ps) + ps.index((n,))] = (0, 0)
        bounds[-1] = (0, 1)
        y = np.r_[np.zeros(l), rhs]
        res = linprog(
            cost,
            A_eq=C,
            b_eq=y,
            bounds=bounds,
            method="highs-ds",
            options={"primal_feasibility_tolerance": 1e-10},
        )
        assert res.success, res.message
        if extra in [2, 3]:
            print(
                "dual",
                extra,
                *(round(float(c) * 10**12) for c in res.eqlin.marginals),
                flush=True,
            )
        print(
            "size",
            n,
            "new tests",
            l - low,
            "p",
            round(res.fun, 10),
            "max error",
            format(np.max(abs(C @ res.x - y)), ".3g"),
            flush=True,
        )


n = 21
screen(n)
