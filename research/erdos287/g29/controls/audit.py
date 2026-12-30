"""Exact boundaries, placement, family size, analytic margins and negative controls."""

from pathlib import Path
from fractions import Fraction as F
from math import lcm, prod, factorial, isqrt
import re, sys

sys.set_int_max_str_digits(0)
root = Path(__file__).resolve().parents[1]


def exp_interval(x):
    # For the positive arguments below the tail decreases at least geometrically.
    assert 0 <= x <= 60
    s = sum(F(x) ** k / factorial(k) for k in range(181))
    return (s, s + 2 * F(x) ** 181 / factorial(181))


ex = exp_interval


def exp(x):
    return ex(F(x))[0]


assert ex(F(".69"))[1] < 2 < exp(".7")
assert (
    ex(F(9))[1] < 11732 < exp("9.4") and 5 * 10**11 < exp(27) and F("9.4") < exp("2.25")
)
assert exp(1) > F(2718281828, 10**9)
assert ex(F("1.04"))[1] < 3 and exp("1.92") > 4
assert 9**2 > 2**6 and 3**5 < 2**8 and 5**4 > 2**9 and 5**5 < 2**12
assert F(1, 3) + F(3, 10) + F(9, 32) - F(5, 17000) > F(91, 100)
assert F(1, 3) + F(8, 25) + F(12, 40) < F(954, 1000)
assert F(3, 17000) + F(9, 100) + F(1, 3) < F(1, 2)
assert 17000 * F(46, 1000) > 780 and 10000 < 2**14
assert 27 + F("9.4") + 6 * F("2.25") < 50
assert 2 * 11732 < 27 * 11730
assert F(20) + 7 * F("9.4") + 11 * F("2.4") < F(11730, 2)
assert exp("2.4") > 10
for b, target in [(10, 438), (1000, 500), (10000, 820)]:
    bound = F(51, 11680) * (1 + F(2 * b + 1, 23360)) + F(b, 10**11)
    assert bound < F(target, 100000)
    print("X/width <=", b, "exception fraction <", bound, "<", F(target, 100000))
R = 29 * 1066001**849 - 1
d = 1 + 2675 * (2**17000) * lcm(*range(1, 321))
stride = int(
    re.search(
        r"def d : ℕ := 1 \+ (\d+) \* 2\^17000", (root / "lean/G29Rows.lean").read_text()
    )[1]
)
assert (stride << 17000) + 1 == d
p = (6170 * d + 1) // 6171
r = (10621 * d - 1) // 10620
s = (11186 * r + 1) // 11187
assert p < d < s < r
assert (
    6171 * p == 6170 * d + 1
    and 10620 * r + 1 == 10621 * d
    and 11187 * s == 11186 * r + 1
)
assert 6170 * d + 1 < 10621 * d < 11187 * s < 14557 * s <= 14561 * p < 14561 * d
assert 2**17000 < R < 6170 * d < 12196 * d < 12220 * d < 14561 * d < 2**19937
assert 12196 * d - R - 1 > 0
f = F(6026 * d - 1, 12196 * d - R - 1)
assert F(49409, 10**5) < f < F(49410, 10**5)
assert F(99562, 10**5) * f > F(4919, 10**4)
print(
    "Historical comparison interval, exclusion share in (0.49409,0.49410), joint share >0.4919 on paper"
)
parts = [
    ("lower", 6170 * d + 1, 12196 * d, 10),
    ("upper", 12220 * d + 1, 14561 * d, 10),
]
assert 14561 * d - (6170 * d + 1) == 8391 * d - 1
assert sum(y - x for _, x, y, _ in parts) == 8367 * d - 2
assert 8367 * d - 2 + 24 * d + 1 == 8391 * d - 1
prev = 14561 * d
for n in (19937, 21701, 23209, 44497):
    X = 1 << n
    end = 2718281828 * X // 10**9 + 1
    assert prev < X < end < 3 * (X - 1) < 2**50000
    assert 10**9 * (end - 1) <= 2718281828 * X < 10**9 * end
    prev = end
    start = 2718 * X // 1000 + 1 if n != 44497 else X
    if n != 44497:
        assert 1000 * (start - 1) <= 2718 * X < 1000 * start
    parts.append((str(n), start, end, 10000 if n != 44497 else 10))
for name, x, y, b in parts:
    assert x >= 1 << 17000 and y <= 3 * x and b * (y - x) >= x
    n = x.bit_length() - 1
    blocks = (2 ** (n // 3), 3 ** (n // 5), 5 ** (n // 8))
    B = prod(blocks)
    a0, a1 = (x + B - 1) // B, (y - 1) // B
    assert x <= B * a0 <= B * a1 < y and a1 * max(blocks) <= isqrt(x)
    assert a1 - a0 + 1 >= 2**766
    print(
        name,
        "bits of X, width, step, count of multiples",
        *(z.bit_length() for z in [x, y - x, B, a1 - a0 + 1]),
    )
for e in (1680, 1728):
    u = 1129 ** (e // 2)
    t = u**2
    M = (3 * u + 1) * (6 * u + 3)
    m = 6 * t
    assert R < M < 6170 * d if e == 1680 else 14561 * d < M < 2**19937
    assert (
        m < M // 3 < 7 * t
        and 3 * m < M < 4 * m
        and 13533 * M < 100000 * m
        and 27 * m <= 10 * M
    )
    A = {6, 8, 9, 10, 14, 16, 17, 18}
    assert sum(factorial(18) // j for j in A) % 1129 == 0
    zeros = {8 * t - 1, 18 * t - 1}
    ones = {t * j for j in A} | {M, 8 * t - 2, 18 * t - 2}
    empty = {t * j for j in range(6, 19) if j not in A} | zeros
    assert all(x % 1129 for x in zeros | {M, 8 * t - 2, 18 * t - 2})
    assert len(empty) == 7 and len(ones) == 11 and m in ones and M in ones
    assert all(x + 1 not in empty for x in empty) and empty.isdisjoint(ones)
    assert all(x + 1 in ones and x - 1 in ones for x in zeros)
    # Alternating parity plus forced ones plus neighbours of holes on a single row.
    assert exp("1.5") > 4 and F(3, 4) + F(26, m) < 1 and F(104, 100) - F(7, m) > 1
    print(
        "earlier start",
        e,
        "top pattern and pins compatible, no two forced zeros adjacent",
    )
print(
    "PASS. Arithmetic only. Analytic realization and prime-count inequalities are separate paper inputs."
)
