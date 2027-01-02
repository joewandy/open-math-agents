"""Full-grid sign envelope and directed lower moment at total log size one."""

import io
import json
from contextlib import redirect_stdout
from fractions import Fraction as Q
from math import factorial, prod
from pathlib import Path
from runpy import run_path

with redirect_stdout(io.StringIO()):
    m = run_path("/src/g41/direct/checks/coupled.py")
raw = json.loads(
    Path("/src/g41/pair/signed/envelope.json").read_text(),
    object_pairs_hook=m["unique"],
)
coef = {tuple(map(int, q.split(","))) if q else (): c for q, c in raw.items()}
unit = 10**7
assert coef[()] == unit and len(coef) == len(raw) <= 721
for q, c in coef.items():
    assert type(c) is int and 0 < abs(c) <= 2 * unit
    assert (
        q == tuple(sorted(q)) and all(4 <= i <= 32 for i in q) and sum(q) + len(q) <= 33
    )
prefix = {q[:i] for q in coef for i in range(len(q) + 1)}


def value(x):
    dp = {(): 1}
    for i in x:
        for q, c in tuple(dp.items()):
            p = q + (i,)
            if p in prefix:
                dp[p] = dp.get(p, 0) + c
    return sum(coef.get(q, 0) * c for q, c in dp.items())


def rows(n=65, lo=4):
    yield ()
    for i in range(lo, min(n, 32) + 1):
        for x in rows(n - i, i):
            yield (i,) + x


masses = [value(x) for x in rows()]
assert len(masses) == 166462
M = max(map(abs, masses))
print("terms, profiles, maximum, denominator", len(coef), len(masses), M, unit)
assert M <= 1001 * unit // 1000
assert 1 - Q(".4875") - Q(33, 65) > Q(".0048")


def down(x):
    return x * 10**12 // 1


def gain(r):
    low = Q(0)
    for j in range(1, r):
        for x in m["profiles"](r, 65 - j):
            F = Q(max(0, m["point"](x)), m["unit"])
            B = m["multiplicity"](x)
            vertices = [
                tuple(b + int((i == l) == (j == 1)) for i, b in enumerate(x))
                for l in range(r)
            ]
            L = 1 / prod(b + Q(j, r) for b in x)
            U = sum(Q(1, prod(v)) for v in vertices) / r
            assert L <= U
            a = (-1) ** r * F * Q(value(x), M)
            low += Q(65, B * factorial(r - 1)) * min(a * L, a * U)
    print("signed term negated, down in 1e-12", r, down(low))
    return low


shift = (1 - Q("1e-8")) * (gain(2) + gain(3) - Q("1e-8")) - Q("1e-8")
count = 1 / Q("1.00001") - Q(".000000031") / Q("3.187") - Q("1e-8")
floor = (Q("2.44074") ** 2 + shift**2) * count - Q("1e-8")
print(
    "shift lower, price lower, ratio lower in 1e-12",
    down(shift),
    down(floor * Q(".99999") ** 2),
    down(floor / Q("2.444032") ** 2),
)
assert (
    shift > Q("1.07")
    and floor * Q(".99999") ** 2 > Q("7.1")
    and floor / Q("2.444032") ** 2 > Q("1.188")
)
print("PASS for the modified comparison law only")
