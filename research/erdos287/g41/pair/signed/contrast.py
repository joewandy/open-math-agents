"""Thresholds, signed test and parity comparison, all rational."""

import io
from contextlib import redirect_stdout
from fractions import Fraction as Q
from runpy import run_path

with redirect_stdout(io.StringIO()):
    m = run_path("/src/g41/direct/checks/pair.py")


def ceil(q):
    return -(-(10**12) * q // 1)


def floor(q):
    return 10**12 * q // 1


hi2, hi3 = [x[0] + Q("0.00000001") for x in m["charges"][:2]]
# Previous directed lower integral results, with fresh transfer allowance.
lo2, lo3 = Q("1.69520424"), Q(".74553577")
lo = lo2 + lo3
hi = hi2 + hi3
print("cost per hit length 2, 3 up in 1e-12", ceil(hi2), ceil(hi3))
print("joint floor and ceiling in 1e-12", floor(lo), ceil(hi))
for a, b in ((lo2, hi2), (lo3, hi3)):
    print("interval endpoints in 1e-12", floor(a), ceil(b))
u = Q("1.078")
print("sufficient via lower mass, down", floor(u * Q(".99999") ** 2 * lo**2))
assert u * Q(".99999") ** 2 * Q("2.44073") ** 2 > Q("6.42169")
assert u * Q("1.00001") ** 2 * Q("2.444032") ** 2 < Q("6.44")
assert Q("6.44") > u * Q(".99999") ** 2 * Q("2.44073") ** 2
# Conditional product and common-sign draws on the frozen eligibility mask.
# The Cauchy and Mask (1) bounds apply to the total over all groups.
eps = Q(1, 10**8)
t = Q("3.187")
countlo = 1 / Q("1.00001") - Q(".000000031") / t - eps
counthi = Q("1.00003") + eps
gap = (lo2 - hi3) * (1 - eps) - eps
base = hi**2 * counthi + eps
cost = (lo**2 + gap**2) * countlo - eps
other = Q(2) * (hi2**2 + hi3**2) * counthi + eps * 10
print("parity shift per hit lower, down", floor(gap))
print(
    "product ratio upper, shared sign ratio lower and upper",
    ceil(base / lo**2),
    floor(cost / hi**2),
    ceil(other / lo**2),
)
print("shared sign ordered cross cost lower in T units", floor(cost * Q(".99999") ** 2))
print("same-sign 22, 23, 33 complete profile contributions, H units")
for h, k in [(lo2, hi2), (lo3, hi3)]:
    print(
        "same length lower/upper",
        floor((1 + (1 - eps) ** 2) * h**2 * countlo - eps),
        ceil(2 * k**2 * counthi + eps),
    )
print(
    "both orders mixed upper",
    ceil(2 * hi2 * hi3 * (1 - (1 - eps) ** 2) * counthi + eps),
)
assert cost / hi**2 > Q("1.145") and base / lo**2 < Q("1.004")
print("prime clustering upper, paid share lower, shared sign in comparison")
cluster = 1 + 2 * Q("3.194") * counthi + eps
print(ceil(cluster), floor(1 / cluster))
assert 1 / cluster > Q(".1353")
print("PASS, two comparison laws only")
for percent in (0, 25, 75, 100, 40, 60):
    f = Q(percent, 100)
    lower = ((1 - f) * (lo**2 * countlo - eps) + f * cost) / hi**2
    upper = ((1 - f) * base + f * other) / lo**2
    assert lower <= upper < Q("1.188")
    assert upper < u if percent < 50 else lower > u
    print("share percent, ratio endpoints in 1e-12", percent, floor(lower), ceil(upper))
assert cost / hi**2 > Q("1.147812") and other / lo**2 < Q("1.154234")
print("PASS on held mixtures")
