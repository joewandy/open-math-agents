"""Exact numerical checks for Mask.md. Run by g41/wide.sh with input on stdin."""

import runpy
import sys
from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
from math import factorial, isqrt
from pathlib import Path


def ceil_dec(x, places=10):
    u = 10**places
    q = -(-x * u // 1)
    return f"{q // u}.{q % u:0{places}d}"


def root_upper(x):
    u = 10**16
    q = F(isqrt(x * u * u // 1) + 1, u)
    assert q * q >= x
    return q


eta = F("1e-8")
a = F("1e-10")
Tlo = F(".01249") * (1 - a) * (2828 - F("20.001")) ** 2 / ((1 + a) * (2828 - 19))
Thi = F(".01249") * (1 + a) * (2831 - F("18.999")) ** 2 / ((1 - a) * (2831 - 19))
assert Tlo > 35 and Thi < F("35.122")
assert F("1.01") * F(".01249") * F("1e-14") / (2809 * F(".000009") ** 2) < F("1e-9")
assert F(".025") + 2 * 8197 * eta + F("1e-12") < F(".026")
assert F(3 * 72, 4097) < F(".1")
assert F(1, factorial(101)) / eta < F("1e-100")
assert F(".5") / eta - F("1e-8") > 1 / F("3e-8")
assert (F("1e-8") + F("1e-90")) / (F(".5") / eta - F("1e-8")) < F("1e-12")
print("Scale and block arithmetic verified")

lo, hi = F(".99999"), F("1.00001")
assert (1 - F("1e-12")) * (1 - F("1e-70")) * (1 - F("1e-8")) > lo
assert (1 + F("1e-12")) * (1 + F("1e-70")) * (1 + F("1e-8")) < hi
assert lo * Tlo / 11 > 3 and hi * Thi / 11 < F("3.2")
assert (1 + F("1e-12")) ** 2 * (1 + F("1e-7")) < 1 + F("1e-6")
second = F("1e-8") + (1 + F("1e-6")) / lo**2
variance = second + hi - 2
assert second < F("1.00003") and 1 / second > F(".9998")
assert variance < F(".00004")
print("Upper bounds divided by t squared", ceil_dec(second), ceil_dec(variance))

src = Path("/src/g41/credit/checks/price.py")
result = StringIO()
old_argv = sys.argv
try:
    sys.argv = [str(src), "16"]
    with redirect_stdout(result):
        runpy.run_path(str(src), run_name="__main__")
finally:
    sys.argv = old_argv
lines = result.getvalue().splitlines()
assert lines == src.with_suffix(".txt").read_text().splitlines()[-4:]
assert lines[0].startswith("grid 672 ")
_, left, right, *_ = lines[2].split()
assert lines[2].startswith("signed ")
strip = 40 * 20 * 21**40 * 10**12 * F("3e-100")
assert strip < F("1e-20")
assert F(int(left), 10**8) - F("1e-6") > F(".994")
assert F(int(right), 10**8) + F("1e-6") < F("1.005")
print("Grid 672 reproduced", lines[2])
assert F(".994") - F(1, 3) > F(".66")
assert sum(F(3**i, factorial(i)) for i in range(10)) > 20
var = F(".00021")
deficit = F(".05") * (hi + F("3.2") * (hi - 1)) + var * F("3.2") ** 2 / 2
assert deficit < F(".0511")
theta = F(".0052") + F(".34") * F(".0511") + F(".66") * root_upper(F(".0511") * var)
assert theta < F(".025")
print(
    "Comparison law only. Upper bounds on empty groups and Theta",
    ceil_dec(deficit),
    ceil_dec(theta),
)
