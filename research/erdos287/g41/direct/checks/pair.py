"""Composite-only second moment route. Exact rational price intervals."""

import io
from contextlib import redirect_stdout
from fractions import Fraction as Q
from math import comb, factorial, prod
from runpy import run_path

with redirect_stdout(io.StringIO()):
    m = run_path("/src/g41/direct/checks/coupled.py")
point, profiles, mult = (m[key] for key in ("point", "profiles", "multiplicity"))
N, unit, z = (m[key] for key in ("N", "unit", "z"))


def charge(r):
    total = diag = 0
    scale = 10**25
    for j in range(r):
        v = sum((-1) ** l * comb(r, l) * (j - l) ** (r - 1) for l in range(j))
        vol = Q(v, factorial(r - 1)) + Q(N, 10**30)
        for x in profiles(r, N - j):
            val = point(x)
            if val <= 0:
                continue
            p = [1]
            for i in x:
                p.append(0)
                for t in range(len(p) - 1, 0, -1):
                    p[t] = (i + 1) * p[t] + i * p[t - 1]
                p[0] *= i + 1
            den = mult(x) * comb(r, j) * prod(i * (i + 1) for i in x)
            num = scale * N * val * p[j] * vol.numerator
            bot = den * unit * vol.denominator
            total += -(-num // bot)
            diag += -(-num * val // (bot * unit))
    return Q(total, scale), Q(diag, scale)


charges = [charge(r) for r in range(2, N // z + 1)]
print("Composite costs in units per prime hit with transfer allowance")
H0 = Q(".99999") * Q("35.0834257")
m0 = Q("1.00001")
T = Q("35.0834264")
for end, a, x, y in [
    (3, Q("2.44073"), Q(".63"), Q("9.79")),
    (16, Q("2.66619"), Q(".71"), Q("10.77")),
]:
    mu, sq = (sum(row) + Q(1, 10**8) for row in zip(*charges[: end - 1], strict=True))
    target = (
        2 * x * ((1 - x / 2) * Q("11.851648") + y - Q("14.17254"))
        + 2 * y * a
        - 11 * y * y * m0 / H0
    )
    cross = (target - sq) * 11 * H0 / (T * T)
    bound, second, factor = {
        3: (Q("6.44"), Q("22.445"), Q("1.078")),
        16: (Q("7.86"), Q("27.084"), Q("1.101")),
    }[end]
    assert (
        factor * mu * mu * Q("1.00001") ** 2 < bound
        and sq + bound * T * T / (11 * H0) < second < target
    )
    print(
        "max length",
        end,
        "ceiling mass, square in 1e-12",
        -(-mu * 10**12 // 1),
        -(-sq * 10**12 // 1),
    )
    print(
        "thresholds second, cross, ratio down in 1e-12",
        *(v * 10**12 // 1 for v in (target, cross, cross / mu**2)),
    )
    print("sufficient second, cross, ratio", second, bound, factor)
print("PASS for the diagonal and conditional cutoffs only")
