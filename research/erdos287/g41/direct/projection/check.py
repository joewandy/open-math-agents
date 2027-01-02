"""Rational enclosures for G41's projection and switched separation test.

No estimate on the remaining partner sum is asserted. The logarithm routine
uses the positive odd series for 2*atanh, with a geometric bound on the rest.
"""

from fractions import Fraction as F
from itertools import product

assert __debug__


def local_log(x):
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    n = 36
    lower = sum(2 * z ** (2 * j + 1) / (2 * j + 1) for j in range(n))
    return lower, lower + 2 * z ** (2 * n + 1) / ((2 * n + 1) * (1 - z * z))


def out(x, upper=False, digits=20):
    sign = -1 if upper else 1
    unit = 10**digits
    return F(sign * (sign * x * unit // 1), unit)


a2, b2 = local_log(F(2))


def log_bounds(x):
    assert x > 0
    shift = x.numerator.bit_length() - x.denominator.bit_length()
    if x < F(2) ** shift:
        shift -= 1
    low, high = local_log(x / F(2) ** shift)
    return out(low + min(shift * a2, shift * b2)), out(
        high + max(shift * a2, shift * b2), True
    )


def report(title, lo, hi):
    assert lo <= hi
    print(
        title,
        "in 1e-12 units",
        int(10**12 * out(lo, digits=12)),
        int(10**12 * out(hi, True, 12)),
    )


k = 11 << 4079
el, eu = log_bounds(F(k))
assert 2828 < el < eu < 2831
report("log k", el, eu)
eta, y, delta, lam = map(F, (".01249", "1e-14", ".0125", ".474"))
err, e = F("1e-16"), F("1e-5")

# t=log V. Use log B >= 10000*4083*k^2*log(2)-1, V>B/2.
t0 = 20000000 * k * k
assert 10000 * 4083 * k * k * a2 - 2 > t0
assert 1000 * k**3 * eu + 10 < t0**2
# log W <= Z log Z, log Z <= k².  Also D-prime support and Z > k^10.
assert 902 * eu < a2 * 2**2039
assert 10 * eu < k * k and 3 * k * k < F(".005") * t0
# For t>=t0, (1+t)^2 exp(-.005t) decreases.
assert t0 > 400
assert 1 + k < 2**4090 and 4090 < 4 * k + 3
assert 10**6 * 2 < 2**21
assert 21 + (4 * k + 3) + 2 * log_bounds(F(1 + t0))[1] < F(".005") * t0
assert F(".095") * t0 > 21 and F(".9") * t0 > 21
# w'^{-1} <= 24 log Z <= 24 k².  V > t0^5 by exp(t)>=t^6/720.
assert t0 > 720
h_ratio_upper = eta / (k * (el - 19))
h_ratio_lower = eta / (k * (eu - 19))
assert h_ratio_upper / y < err / 4
assert k**4 * 24 * k**2 / (h_ratio_lower * t0**5) < err / 4
assert F(1, k**2) < err
assert 24 * k**2 * k**4 / t0**5 < err
assert 10 * (k + 3) ** 2 / F(k**10 - 1) < F("1e-14")
# log(1+Y0/h) = log k + log(1/k + y*(log k-19)/eta).
u = el + log_bounds(out(F(1, k) + y * (el - 19) / eta))[0]
v = eu + log_bounds(out(F(1, k) + y * (eu - 19) / eta, True))[1]
assert eu - 20 < u < v < el - 19
low = eta * (u - err) ** 2 * (1 - err) / ((eu - 19) * (1 + err))
high = eta * (v + err) ** 2 / ((el - 19) * (1 - err))
assert 35 < low <= high < F("35.122")
assert F("35.083426062525") < low <= high < F("35.083426062526")
assert (v + err) * h_ratio_upper < 1
report("T", low, high)
mu = k * h_ratio_upper * (v + err) / (1 - err)
spare = delta - mu - 4 * y
assert spare > F(".000009")
cheb = F("1.01") * k * h_ratio_upper * y / spare**2
assert cheb < F("2.28e-10")
assert (y + err) / (lam - 2 * err) < F("3e-14")
assert cheb + F("3e-14") + F("1e-12") + F("1e-9") < F("1e-8")
report("short-tail upper", 0, cheb)
# Support for unmarked and marked tests, allowing the fixed modulus.
assert 2 * (lam + delta) == F(".973") < F(".98")
assert lam + 2 * delta == F(".499")
assert lam + 2 * delta + F(".0001") < F(".4995")
# For tau(m)^(2k+1), Cauchy uses log^(2^(4k+3)).
assert 2 * (2 * k + 1) + 1 == 4 * k + 3
assert 3 * k < 2**4090 and 4090 < 2 * k + 1
# Log weight replacement via 2|PQ| <= P²+Q².
assert F("0.0000005") * (1 + e + (lam + e) * 36 + e * 36**2) < F("0.000001") * 35
print("supports 0.973, 0.499 plus fixed modulus below X^0.0001")


def projection(rate):
    return ((1 - 8 * e) * rate + lam - 3 * e) / (3 * (1 - e))


def base(rate):
    return 1 + F("1.000001") * F("2.491") * rate / (11 * (1 - e)) + F("1e-6")


def edge(rate):
    return (
        rate * (F("3.221") * F(".04468") + F("1.0002") * F(".00524")) / (11 * (1 - e))
    )


def tail(rate):
    return rate * F("5.221") * F(".0000245") / (11 * (1 - e))


def charged(rate):
    return base(rate) + edge(rate) + tail(rate)


assert lam - (F("1e-8") * lam + 2 * err + F("1e-12")) > F(".473991")
assert (1 + F("1e-8")) * (lam + 2 * err) + F("1e-12") < F(".47401")
assert F("4.22") + F("1.000001") * F("1.0001") < F("5.221")
assert F("4.22") - F(".999999") * (1 - e) < F("3.221")
assert (1 + e) * F("1.000001") < F("1.0002")
assert (1 - 8 * e) * low + lam - 3 * e > 3 * (1 - e) * F("11.851648312629")
assert (1 + 6 * e) * low > lam - 3 * e
assert charged(high) < F("9.421018784286")
assert base(high) + tail(high) < F("8.945297670555")
assert projection(35) > F("11.82")
assert base(F("35.122")) < F("8.954")
assert edge(F("35.122")) < F(".477")
assert tail(F("35.122")) < F(".00041")
prior = F("9.43141")
assert prior + F("2.38") < F("11.82")
assert prior + F("2.25") < 23 - 396 * (1 + e) / (35 * (1 - e))
assert prior + F("2.21") < 23 - 132 * F(".086")
for title, fn in [
    ("projected lower threshold", projection),
    ("base + edge + tail", charged),
    ("base + tail", lambda x: base(x) + tail(x)),
]:
    report(title, fn(low), fn(high))
for title, fn in [
    ("projection", projection),
    ("occupancy", lambda x: 23 - 396 * (1 + e) / (x * (1 - e))),
    ("payment", lambda x: 23 - 132 * F(".086")),
]:
    report(
        title + " budget after three charges",
        fn(low) - charged(high),
        fn(high) - charged(low),
    )
    report(
        title + " budget before four-factor charge",
        fn(low) - base(high) - tail(high),
        fn(high) - base(low) - tail(low),
    )

for fn, after, before in [
    (projection, "2.43062", "2.90635"),
    (lambda x: 23 - 396 * (1 + e) / (x * (1 - e)), "2.29137", "2.76709"),
    (lambda x: 23 - 132 * F(".086"), "2.22698", "2.70270"),
]:
    assert charged(high) + F(after) < fn(low)
    assert base(high) + tail(high) + F(before) < fn(low)

# Spot-check exact correction identities including empty and uneven triples.
for counts in product((0, 1, 10, 11, 12, 13, 28), repeat=3):
    c = sum(counts)
    a = sum(j > 0 for j in counts)
    defect = sum((j - 11) * (j - 12) for j in counts if j)
    dispersion = sum((j - F(c, 3)) ** 2 for j in counts)
    assert sum(j * j for j in counts) == F(c * c, 3) + dispersion
    assert dispersion == defect + 132 * (3 - a) - (c - F("34.5")) ** 2 / 3 + F(".75")
print("PASS (conditional margins, no estimate on the remaining signed sum)")
