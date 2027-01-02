"""Test the high same-group ratio law of pair/signed section 4."""

import io
from contextlib import redirect_stdout
from fractions import Fraction as Q
from math import factorial, prod
from runpy import run_path

with redirect_stdout(io.StringIO()):
    ref = run_path("/src/g41/pair/signed/envelope.py")
m = ref["m"]


def upper(r):
    result = 0
    for j in range(1, r):
        for x in m["profiles"](r, 65 - j):
            a = Q(max(m["point"](x), 0), m["unit"]) * Q(
                (-1) ** r * ref["value"](x), ref["M"]
            )
            L = 1 / prod(b + Q(j, r) for b in x)
            U = (
                sum(
                    Q(1, prod(b + int((i == l) == (j == 1)) for i, b in enumerate(x)))
                    for l in range(r)
                )
                / r
            )
            result += Q(65, m["multiplicity"](x) * factorial(r - 1)) * max(L * a, U * a)
    return result


def ceil(x):
    return -((-x) * 10**9 // 1)


shift = upper(2) + upper(3) + Q("1e-7")
eps = Q("1e-8")
m0 = Q("1.00001")
lo, hi = Q("2.44074"), Q("2.444032")

v = Q("1.00003") - 1 / m0
assert v < Q(".00633") ** 2
nu = Q("2.4424")
assert max(hi - nu, nu - lo) < Q(".00167")
var = 2 * nu**2 * v + 2 * Q(".00167") ** 2 * Q("1.00003")
assert var < Q(".00049")
s = Q("1.08551")
assert ref["shift"] < shift < s
# Even maximally adverse dependence of the signs.
neg = 1 / (3 * Q(".99999")) + 2 * Q(".00633") * Q("1.00001") + v
assert neg < Q(".34604")
print(
    "up in billionths, shift bound, mean-score variance, loss factor",
    *[ceil(k) for k in (shift, var, neg)],
)
for beta in map(Q, (".84", ".858", "1")):
    ordinary = (1 - beta) * hi**2 / Q(".99999") + (1 + beta) * var
    signed = s**2 * (Q("1.00003") + beta * neg)
    weighted = (ordinary + signed + eps) / lo**2
    print(
        "far multiplier",
        beta,
        "upper in billionths, arbitrary signs, independent groups",
        ceil(weighted),
        ceil((ordinary + s**2 * Q("1.00003") + eps) / lo**2),
    )
    if beta == Q(".84"):
        assert weighted < Q(".4165") < Q(".4204")
print("PASS for signed models only")
