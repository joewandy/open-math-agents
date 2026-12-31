"""Rational checks for the switched upper-bound argument in switch.md.

No external packages or floating-point decisions. The grid estimates are for
one chosen parameter set and give inequalities, not an optimum.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import prod

B = F("0.53799")
A = F("0.144")
C = F("0.226")
N = 4096
G = 1024
SCALE = 10**15


def lo(t: F) -> F:
    return F(t * SCALE // 1, SCALE)


def hi(t: F) -> F:
    return -lo(-t)


def log_bounds(t: F) -> tuple[F, F]:
    assert 1 <= t <= 2
    z = (t - 1) / (t + 1)
    m = 17
    # The omitted terms have positive coefficients bounded by 2/(2m+1).
    v = 2 * sum(z**k / k for k in range(1, 2 * m, 2))
    tail = 2 * z**(2 * m + 1) / ((2 * m + 1) * (1 - z * z))
    return lo(v), hi(v + tail)


def grid(left: F, right: F, size: int):
    step = (right - left) / size
    for j in range(size):
        yield left + j * step, left + (j + 1) * step


def up_main() -> F:
    assert 3 < B / A < 4
    # Bound numerator at right, denominator at left.
    cells = grid(F(2), B / A - 1, N)
    integral = sum(hi((v - u) * log_bounds(v - 1)[1] / u) for u, v in cells)
    return hi(2 * (1 + integral) / B)


def down_mark() -> F:
    assert 2 < (B - C) / A < (B - A) / A < 3
    cells = grid(A, C, N)
    return sum(lo((v - u) * log_bounds((B - v) / A - 1)[0] / ((B - u) * v))
               for u, v in cells)


def up_triple() -> F:
    # At y = 1/.568, log y < .568. Hence log t <= .568*t + .568 - 1.
    cap = F("0.568")
    assert log_bounds(1 / cap)[1] < cap
    assert 1 - 3 * C > C and (1 + F("1e-9") - 3 * A) / A < 4
    return sum(hi(max(cap / u, 1 / (1 - 2 * v - C)) * prod(
        log_bounds(t)[1] for t in (v / A, v / u, C / u))) for u, v in grid(A, C, G))


def check_numerical() -> None:
    h, j, s = up_main(), down_mark(), up_triple()
    mu = F("3.670")
    assert h < F("4.06") and 0 < j < 1 and 0 < s < 1
    # The paper uses < .001 allowance, including all rounds of transfer.
    u = h - j + s / B + F(".001")
    assert u < mu
    e = F("1e-5")
    gap = F(26, 7) * (1 - e)**2 - (1 + e) * (26 * (1 + e) / 609 + mu)
    assert gap > F(".001")
    print("H upper, J lower, H3 upper (units 1e-15)", *(int(t * SCALE) for t in (h, j, s)))
    print("pair including 0.001 allowance, upper (units 1e-15)", int(hi(u) * SCALE))
    print("Cauchy gap, lower (units 1e-15)", int(lo(gap) * SCALE))


def check_size() -> None:
    low, high = F(554400), F(554600)
    a = F(".00110")
    delta = F(".00112")
    y = F("1e-13")
    l, r = log_bounds(F(2))
    assert low < l * 800004 and r * 800005 < high
    assert F(2718, 1000)**10 * y * low > a and y * high < a / 2
    assert a * (low - 11)**2 / (high * (1 + F("1e-10"))) > 609
    assert a * (1 + 1 / low) / (1 - F("1e-10")) < F(".001101")
    c = F(".000018")
    assert delta - F(".001101") - 4 * y > c
    assert F("1.01") * a * y / low / c**2 < F("1e-11")
    assert C + 2 * A < B and 2 * C < B and 2 * F(".25") < B
    assert 2 * delta == F(".00224")
    assert F(".538") - F(".000004") - B >= F(".000006")
    assert F(".0761") + F(".038") + 7 * 2 * delta + F("5e-11") < A


def check_patterns() -> None:
    # A finite diagnostic only. A sequence records the eligible prime factors
    # with multiplicity. Residual factors above the upper limit are harmless.
    tested = 0
    for n in range(7):
        for row in combinations_with_replacement(range(6), n):
            count = 0
            for p, q, r in combinations_with_replacement(range(6), 3):
                rest = list(row)
                for t in (p, q, r):
                    if t not in rest:
                        break
                    rest.remove(t)
                else:
                    count += int(not rest or min(rest) >= q)
            assert count >= len(set(row)) - 2
            tested += 1
    assert tested == 924
    print("checked ordered eligible factor patterns", tested)


if __name__ == "__main__":
    check_size()
    check_patterns()
    check_numerical()
