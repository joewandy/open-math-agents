"""An extra square on the G41 sample, with a 30-step long coordinate."""

import io
from contextlib import redirect_stdout
from fractions import Fraction as Q
from math import factorial, prod
from runpy import run_path

with redirect_stdout(io.StringIO()):
    d = run_path("/src/g41/direct/checks/coupled.py")
N, point, prof, unit, mult = (
    d[k] for k in ("N", "point", "profiles", "unit", "multiplicity")
)

a = [
    319,
    319,
    319,
    319,
    317,
    312,
    307,
    302,
    295,
    287,
    276,
    263,
    249,
    234,
    218,
    201,
    184,
    166,
    148,
    131,
    115,
    101,
    87,
    74,
    62,
    51,
    40,
    30,
    21,
    13,
]
assert len(a) == 30 and all(b >= c for b, c in zip(a, a[1:]))


def H(i):
    return Q(sum(a[i:]), 100 * N)


mass = H(0)
var = Q(sum(k * k for k in a), 10000 * N)
assert Q(".025") + Q(30, N) + Q(".00001") < Q(".4993")
assert Q(".025") + Q(60, N) + Q(".00001") < 1


def floor(x):
    return x * 10**9 // 1


def ceil(x):
    return -(-x * 10**9 // 1)


print("slope integral down, square integral up in 1e-9", floor(mass), ceil(var))


def w(x):
    r = len(x)
    assert sum(x) == N and r in (2, 3)
    return H(0) - sum(map(H, x)) + (sum(H(N - i) for i in x) if r == 3 else 0)


def evaluate(r):
    left = right = Q(0)
    total = 0
    for j in range(1, r):
        for x in prof(r, N - j):
            c = point(x)
            if c <= 0:
                continue
            total += 1
            fac = Q(N * c, mult(x) * unit * factorial(r))
            vs = [
                tuple(
                    k + (int(i == l) if j == 1 else int(i != l))
                    for i, k in enumerate(x)
                )
                for l in range(r)
            ]
            ws = [w(v) for v in vs]
            fs = [Q(1, prod(v)) for v in vs]
            for v, g, f in zip(vs, ws, fs, strict=True):
                y = [sum(t) + s for s, t in zip(v, zip(*vs), strict=True)]
                low = Q((r + 1) ** r, prod(y))
                high = (sum(fs) + f) / (r + 1)
                assert 0 < low <= high
                left += fac * min(g * low, g * high)
                right += fac * max(g * low, g * high)
    print(
        "length, positive cells, lower and upper in 1e-9",
        r,
        total,
        floor(left),
        ceil(right),
    )
    return left


score = evaluate(2) + evaluate(3)
theta = Q(".75")
lam = Q("10.18")
energy = 2 * (theta * mass + score) - var
print("integral energy down in 1e-9", floor(energy))
T = Q("35.0834264")
H0 = Q(".99999") * Q("35.0834257")
base = (
    2 * theta * ((1 - theta / 2) * Q("11.851648") + lam - Q("14.17254"))
    + 2 * lam * Q("2.44073")
    - 11 * lam * lam * Q("1.00001") / H0
)
print("base term down in 1e-9", floor(base))

assert (
    mass - Q(".00010") >= Q(".8860")
    and score - Q(".00010") >= Q("1.5760")
    and var + Q(".00010") <= Q("2.2406")
)
gain = 2 * (theta * Q(".8860") + Q("1.5760") - lam * Q(".00001")) - Q("2.2406")
assert gain >= Q("2.23") * Q("1.00001")
print("gain per T after all allowances down in 1e-9", floor(gain))
second = base + Q("2.23")
price = (second - Q("1.89512")) * 11 * H0 / (T * T)
ratio = price / (Q("2.444032") * Q("1.00001")) ** 2
assert second > Q("24.55198948")
assert price > Q("7.1") > Q("1.188") * (Q("2.444032") * Q("1.00001")) ** 2
print("second, cost, ratio down in 1e-9", floor(second), floor(price), floor(ratio))
print("PASS on the stated transfer bounds and separation hypotheses")
