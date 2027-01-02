"""Exact comparisons used by ../Fixed.md, without simulation or a prime oracle."""

from fractions import Fraction as F
from math import factorial, isqrt

k = 11 * 2**4079
eta = F(1, 10**8)
beta = F(39, 80)
eps = F(1, 10**6 * k)
lo, hi = F(15, 42), F(41, 84)
v = 1 - beta
H0 = 100_000_100
assert H0 * eta == 1 + F(1, 10**6)
assert (H0 + 1) * eta > 1 + eps
assert beta / eta + 2 < 10**8
assert 2 * lo > beta and 3 * lo > 1 + eps
assert v == F(".5125") and v - hi == F(41, 1680) > F(".024")
assert hi / lo == F(41, 30) < 2
assert 1 / (v - hi) < 42
assert (v - hi) / eta - 1 >= 1001
assert factorial(1001) >= 2**1000 > 10**300
print(
    "The shortest residual log size is", v, "and the shortest after marking is", v - hi
)

# t = log V >= t0.  The inequality log(1+t) <= sqrt(t) follows by
# differentiation.  Then 2 sqrt(t) <= t/1000 once t >= 4*10**6.
t0 = 2 * 10**7 * k * k
assert t0 > 4 * 10**6
assert 20 + 4 * k + 5 < F(".004") * t0
# Thus 10^6 (1+k+2^(4k+3)) (1+t)^2 < V^.005.
# Use Z as a numerical lower bound for V^.001 only within this script.
Z = 10**12
assert F(".001") * t0 > Z
assert Z**300 > 10**12  # V^.4 / V^.1
assert Z**95 > 10**12  # V^.1 / V^.005
assert F(2, 10**6 * Z**995) + F(4, isqrt(k)) < F(1, 10**40)
assert v > (1 + F(1, Z**995)) / 2  # B0 <= V + V^.005
assert F(".025") + F(1, Z**995) < F(".026")
assert F(".027") < v * F(".4995")
assert v > F(".9") ** 10
assert v / 2 - F(".026") == F(".23025")
assert eta * Z**900 / 2 > 10**9
assert F(".23025") * Z**900 > 10**9
assert (eta - F(1, 10**40)) * Z**900 > 2
assert F(2, 5) > 0 and 2**2 < 2**5
assert eta / (20 * 2) >= F(1, 4 * 10**9)  # log H <= 2 V^.4
assert 3 * H0 < 4 * 10**8
assert 10**9 - 4 * 10**8 > 10**8
assert F(".6") - F(".01") > 2 * F(".2")
assert 10**9 * 10**100 < 2**500 and Z**100 > 5000
print(
    "The moving modulus, residual length, box and divisor powers fit the large-sieve estimates."
)

# A bound for the effect of dividing by the observed prime mass.
z = F(1, 2**500)
d = 1 / (1 + eps)
assert z * (1 + 1 / (eta * d)) / (d - z) < F(1, 10**100)
assert 2 / (factorial(1001) * (v - hi) * d) + F(1, 10**100) < F(1, 10**45)
assert d - F(1, 10**100) > F(".99")
assert ((eps / eta) / d + eps / eta) <= 3 * eps / eta
assert 3 * eps / eta + F(1, 10**100) < F(1, 10**8)
print("The signed bound, prime-complement lower bound and total-mass comparison pass.")
