"""Consistency check for the displayed G41b moment tests only."""

from fractions import Fraction as Q

p = Q(3, 11)
T = Q("35.083426")
t = T / 11
n = 2**4079
lam = t / p
k = Q("1.102")
mu = Q("2.442")
b = (mu * t - p * k) / (1 - p)
e = (Q("2.67") - mu) * t / (1 - p)
# Active groups. Counts 8 and 16. f has one nonzero label.
v = (lam - 8) * (16 - lam)
assert 8 < lam < 16
J = (lam**2 + v) / lam
assert Q("11.851648") < J and J + k < Q("14.17254")
assert 3 * k < Q("8.00526")
# Inactive groups. Mean b, noise +/- h, auxiliary row +/- g.
h, g = Q("2.665"), Q("2.6")
a = Q(".66")
assert p * v * a / t > Q(".886")
assert (1 - p) * h * g / t > Q("1.576")
assert (p * v * a**2 + (1 - p) * g**2) / t < Q("2.2406")
# Split F over unused labels. Require the conditional expected
# diagonal for score f to equal alpha f at an inactive group.
diag = Q("1.89") * t
alpha = (diag - p * k**2) / ((1 - p) * b)
assert 0 < e < 1 and (b + h) / 20 < alpha < b - h
assert diag + (1 - p) * e**2 / 4 < Q("2.001151") * t


def down(x):
    return x * 10**6 // 1


print("J/H and (J+off)/H down in millionths", down(J), down(J + k))
Z = []
for r in range(6):
    both = Q(max(3 - r, 0), 11)
    one = p - both
    neither = 1 - 2 * p + both
    den = t * t * (1 - Q(int(r == 0), n))
    q = (both * lam**2 + (p * (v - lam) if r == 0 else 0)) / den
    x = (both * lam * k + one * lam * b) / den
    z = (
        both * k * k
        + 2 * one * k * b
        + neither * b * b
        + ((1 - p) * h**2 - diag if r == 0 else 0)
    ) / den
    Z.append(z * den / (t * t))
    print("distance, q, x=y, z down in millionths", r, *[down(u) for u in (q, x, z)])
    assert Q("2.73956") <= x + q <= Q("4.130052")
    assert Q("7.2305") <= z + x <= Q("9.5914")
    assert Q("10.8824") <= z + 2 * x + q <= Q("12.8506")
    assert Q("3.24040") + Q(".86285397") * q <= z <= Q("6.83760") + Q(".95946696") * q
    assert z + Q(".86285397") * x >= Q("6.8040346717")
    assert z + Q(".95946696") * x <= Q("9.4661089187")
    for j, lo1, lo2, lo3 in [
        (1, ".29025", ".78308", "1.12527"),
        (2, ".57958", "1.55570", "2.23342"),
    ]:
        assert (
            x + q * j / 11 >= Q(lo1)
            and z + x * j / 11 >= Q(lo2)
            and x + z + (x + q) * j / 11 >= Q(lo3)
        )
    xa = x + one * lam * e / den
    za = z + (one * k + neither * b) * e / den
    # One free label scores -.56 in each active group.
    neg = both * lam * Q(".56") / den
    assert neg < Q(".179023") and xa + q - neg < Q("3.95103")
    assert (
        xa + q >= Q("3.29814")
        and za + x >= Q("8.04988")
        and xa + q + za + x >= Q("11.34803")
    )
    if r >= 3:
        assert q == 0
assert Z[0] < Q("9.345704")
far = (2 * Z[3] + Z[5]) / 3
for beta in map(Q, ("0", ".84", "1")):
    value = (Z[0] - beta * far) / mu**2
    print("far multiplier, normalized contrast down in millionths", beta, down(value))
    assert value > {0: Q("1.188"), Q(".84"): Q(".4204"), 1: Q(".2045")}[beta]
print("PASS for a constructed score law only")
