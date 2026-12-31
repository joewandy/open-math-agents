"""Compare the two G37 scales with the *same* prescribed inequalities."""
from fractions import Fraction as F
from math import factorial


def log2_bounds():
    z = F(1, 3)
    v = 2 * sum(z ** (2*j+1) / (2*j+1) for j in range(18))
    return v, v + 2*z**37/(37*(1-z*z))


lo, hi = log2_bounds()
assert F(".693147") < lo < hi < F(".693148")
assert 42 < 2**6 and 2 < 30 < 2**5
assert 42*30**2 > 2**6 and 6+5*3 < 8*3
# L = 3.72 is larger than 1+e, even with a small placement error.
assert sum(F(1, factorial(n)) for n in range(10)) + F(2, factorial(10)) < F("2.719")
assert F("2.997") / F("8.0001") > F(".37") > F(".36") > F(".332")
assert 2 * 5**20 < 30**10
# Normalizing d_min=1 would require a late-start distance cap below 1/.36.
assert 1 / F(".36") < 3
M39 = 10000 * 2403 * 2**4804
M35 = 10000 * 5669 * (11*2**5665)**2
assert 2**434+3 < M39 < 2**8200 < 2**8200+3 < M35
R = F("3.4141")
lam = F(".50")
assert F(2, 1)/F(".535") > F("3.72")
for a, ceiling in [(8200, F("27.01")), (434, F("1.43"))]:
    print("a =", a, "four-group onset", M39 < 2**a, "eleven-group onset", M35 < 2**a)
    k = 2**(a//2)
    assert a % 2 == 0 and 10000*k*k > 2**a+3
    t_bound = F(".0095") * k/(k-1) * (a//2) * hi
    assert t_bound < ceiling
    print("common short rate below", ceiling)
    for m in (1, 2, 3, 4):
        # Last row gives the relaxed bound for all m >= 4.
        ratio = F((372*m)//100, m) if m < 4 else F("3.72")
        lhs = max(F(0), 1-R/ratio)*ceiling
        print("arc capacity", m, "or higher" if m == 4 else "", lhs, "<", m-lam)
        assert lhs < m-lam
assert (1-3*R/11)*F("36.5") < F("2.52") < (1-3*R/11)*F("36.7")
print("Only the stated moment tests and cutoffs were compared.")
