"""Floating parameter discovery only. Exact checks are in geometry and sign."""

from itertools import product

import numpy as np
from scipy.optimize import linprog, minimize

L = (np.arange(11)[:, None] - np.arange(11)) % 11
L = np.minimum(L, 11 - L)
t = 35.083426 / 11
R = 11.851648
K = 14.17254
mu = 2.44073
l = 0.474
s = 0.54
vf = 1.168
d = 1.89512


def e(z, show=False):
    a, b, c, f, g, h = z
    A = np.array([1, a, b, c, f, g])[L]
    ev = np.linalg.eigvalsh(A)
    if ev.min() <= 0.00001:
        return 2 + 1e5 * abs(ev.min())
    B = np.linalg.inv(A)
    rho = np.linalg.eigvalsh(B[:3, :3])[-1]
    rs = A[0].sum()
    limit = (
        2 * h * (mu + (R + s - K) / t)
        - h * h * ((rho * R - l * B[0, 0]) / t - 1 / rs)
        - (d - vf) / t
    )
    limit += min(0, (2 * h - h * h * rho) * (K - R) / t)
    if show:
        print(
            np.round(z, 4),
            "rs, rho",
            round(rs, 4),
            round(rho, 4),
            "gain",
            round(limit, 6),
            round(limit / mu**2, 6),
            "cap",
            rs * mu**2 + limit,
            "h*rho",
            h * rho,
            flush=True,
        )
    return -limit


for ix in [[], [2, 3, 4], [0, 1, 2, 3, 4], [2], [3, 4]]:

    def fun(x, show=False):
        z = np.zeros(6)
        z[ix + [5]] = x
        return e(z, show)

    sol = minimize(
        fun,
        [0.0] * len(ix) + [0.75],
        bounds=[(-0.8, 0)] * len(ix) + [(0, 2)],
        method="SLSQP",
        options={"ftol": 1.0e-11},
    )
    fun(sol.x, True)
for v in [0.05, 0.08, 0.10, 0.12, 0.14, 0.15, 0.16]:
    z = [0, 0, -v, -v, -v]
    h = minimize(lambda x: e(z + list(x)), [0.75], method="Nelder-Mead")
    e(z + list(h.x), True)
for pure in (True, False):
    for ix in ([2, 3, 4], [3, 4], [2]):

        def fun(x, show=False):
            z = np.zeros(6)
            z[ix + [5]] = x
            u = e(z, show)
            a = 1 + 2 * sum(z[:5])
            if a <= 0:
                return 1e3
            if pure:
                return (u + 3.39 * a) / (1 - a)
            return u

        sol = minimize(
            fun,
            [-0.403 / len(ix)] * len(ix) + [0.88],
            bounds=[(-0.5, -0.0001)] * len(ix) + [(0, 2)],
            method="SLSQP",
            options={"ftol": 1.0e-11},
        )
        fun(sol.x, True)
        print("pure", pure, -sol.fun)


v = set(
    tuple(sum(p[i] * p[(i + j) % 11] for i in range(11)) for j in (3, 4, 5))
    for p in product((-1, 1), repeat=11)
)
l = np.array(list(v))
r = linprog(
    [0, 0, 0, -1],
    np.c_[-l, np.ones(len(l))],
    np.zeros(len(l)),
    [[1, 1, 1, 0]],
    [1],
    bounds=[(0, 1)] * 3 + [(None, None)],
)
print(r.x, l[np.flatnonzero(r.ineqlin.marginals)])
