"""Directed rational upper sums for LargeFour.md. Display is rounded up."""
from fractions import Fraction as F
from math import factorial

S = F(".012")
WIDTH = F(".450")
H = F(".052001")
HALF = F(1, 2)


def small_log_bound(x):
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    return 2 * sum(z ** (2*j + 1) / (2*j + 1) for j in range(10)) + F(1, 10**9)


LOG2_UPPER = F(".69314719")
assert small_log_bound(F(2)) < LOG2_UPPER
assert F(2, 3**21 * 21) / (1 - F(1, 9)) < F(1, 10**9)


def log_upper(x):
    """Bound the natural log above, with positive arguments >= 1."""
    assert isinstance(x, F) and x >= 1
    n = 0
    while x > 2:
        x /= 2
        n += 1
    return n * LOG2_UPPER + small_log_bound(x)


def simplex_upper(low, total):
    assert 0 < 3 * low <= total
    r = low / (total - low)
    pos = log_upper((total - low) / low) * log_upper((total - 2*low) / low)
    correction = sum(((1-r)**j - r**j) / (j*j) for j in range(1, 17))
    return pos - correction


def up(x, scale=10**10):
    return F(-((-x*scale)//1), scale)


def enclose(n):
    plus = minus = F(0)
    for i in range(n):
        t = H * F(i, n)
        plus += up(simplex_upper(t+S, F(".538001"))) * (H-t)
        if i:
            y = S * F(i, n)
            minus += up(simplex_upper(y, F(".486"))) * (y+S/n)
    x = S/n
    u = log_upper(F(".486") / x)
    plus = plus * H/n / (2*WIDTH*F(".24855"))
    minus = (minus*S/n + x*x*(u*u+u+HALF)/2) / (2*WIDTH*F(".249"))
    return plus, minus


def show(title, *numbers):
    print(title, *(f"{int(up(x)*10**10)//10**10}.{int(up(x)*10**10)%10**10:010d}" for x in numbers))


gamma_lower = sum(F(1, j) for j in range(1, 1025)) - log_upper(F(1025))
assert sum(gamma_lower**i / factorial(i) for i in range(8)) * F(".562") > 1
assert F(4, 7*factorial(6)) + F(2, 10**8) < F(".0009")
assert F(".562") * F("1.0009") * (1+F(1, 10**8))**3 < F(".563")
assert F(".465") / (S+H) > 7
assert F(".538001") * (1-F(".538001")) > F(".24855")
assert F(".474") * (1-F(".474")) > F(".249")
for n in (64, 128, 256):
    p, m = enclose(n)
    show(f"{n} cells", p, m)
assert p < F(".044671") and m < F(".005239")
u = F(".563") / WIDTH * log_upper(1+H/S)
v = F(".563") / WIDTH * (1+2*LOG2_UPPER)
show("short upper costs", u, v)
assert u < F("2.095") and v < F("2.986")
assert F(".04468")*F("2.095") < F(".09361")
assert F(".00524")*F("2.986") < F(".01565")
assert F(".00524")*F("2.095") < F(".01098")
charge = F(36*10, 7*11) * (F(".09361") + F(".01565") + 2*F(".01098"))
show("kernel upper cost", charge)
assert charge < F(".614")
print("all strict comparisons passed")
