"""Falsify a family of candidate implications, using only the rows stated."""

from math import isqrt, lcm
from itertools import combinations
from fractions import Fraction as F
from math import factorial


def masks(p, a, k):
    w = [pow(j, -1, p) for j in range(a, k + 1)]
    s = [0]
    for r in w:
        s += [(x + r) % p for x in s]
    return [
        tuple(j for j in range(a, k + 1) if x >> (j - a) & 1)
        for x, r in enumerate(s)
        if not r
    ]


for e in [1680, 1728]:
    u = 1129 ** (e // 2)
    t = u * u
    N = (3 * u + 1) * (6 * u + 3)
    L = 13533 * N // 100000 + 1
    U = (10 * N + 26) // 27
    assert N // t == 18 and (L - 1) // t == 2 and (U - 1) // t == 6
    assert U < 8 * t - 1 and N > 18 * t
    print("1129", e, "first allowed cofactor, counts for no demands, 8, 18, both")
    for a in range(3, 8):
        choices = masks(1129, a, 18)
        counts = [
            sum(set(d) <= set(J) for J in choices) for d in ((), (8,), (18,), (8, 18))
        ]
        print(a, *counts, next((J for J in choices if 8 in J and 18 in J), "-"))
        if a == 7:
            assert counts == [4, 1, 1, 0]
        if a == 3:
            assert any(8 in J and 18 in J for J in choices)
    assert (N // 3 - 1) // t + 1 == 7
    # Independently clear the fractions with 18! and enumerate combinations.
    assert {
        subset
        for size in range(13)
        for subset in combinations(range(7, 19), size)
        if sum(factorial(18) // j for j in subset) % 1129 == 0
    } == set(choices)
    # At m=N/3 both omissions require 8,18. Deleting one or both
    # permits the remaining demands (the released sites are free in this model).
    assert all(any(set(d) <= set(J) for J in choices) for d in ((8,), (18,), ()))
    # Endpoints and neighbours are not extra multiples of t.
    assert all(n % t for n in [N, N // 3, 8 * t - 2, 18 * t - 2, 8 * t - 1, 18 * t - 1])

p = 1879
assert all(n % j for n in (1879, 15031, 22549) for j in range(2, isqrt(n) + 1))
assert (8 * p - 1, 12 * p + 1) == (15031, 22549)
rows = masks(p, 1, 13)
print("1879. Admissible masks", rows)
assert [sum(set(d) <= set(J) for J in rows) for d in [(8,), (12,), (8, 12)]] == [
    1,
    2,
    0,
]
print("After the necessary lower cut", masks(p, 2, 13))
print(
    "Exponents 2..80, small divisor kills per neighbour (no primality inference on survivors)"
)
for i, sign in [(8, -1), (12, 1)]:
    remaining = [
        e
        for e in range(2, 81)
        if all((i * pow(p, e, r) + sign) % r for r in range(2, 300))
    ]
    print(i, len(remaining), remaining)
print("Exact joint lift beyond the prefix must justify both prime hypotheses.")

# Try lifting the exponent, in the actual ranges at the same cofactor lengths.
d = 2675 * 2**17000 * lcm(*range(1, 321)) + 1
R = 29 * 1066001**849 - 1
for a, b in ((R, 12196 * d), (12220 * d, 1 << 34000)):
    e = 1
    while 14 * p**e <= a:
        e += 1
    assert a < 13 * p**e and 14 * p**e < b
    print(
        "first exponent",
        e,
        "small factors",
        [
            (
                j,
                next(
                    (r for r in range(2, 10000) if (j * pow(p, e, r) + s) % r == 0),
                    None,
                ),
            )
            for j, s in ((8, -1), (12, 1))
        ],
    )
