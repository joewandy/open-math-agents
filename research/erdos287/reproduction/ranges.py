"""Compare exact interval endpoints. No primality or proof checking here."""
from math import lcm

if not __debug__:
    raise SystemExit("Enable assertions to compare endpoints")


def digits(n):
    # Use exact integer comparisons without huge decimal string conversions.
    k = n.bit_length() * 30103 // 100000 + 1
    while n < 10 ** (k - 1):
        k -= 1
    assert 10 ** (k - 1) <= n < 10 ** k
    return k


u = 5**24 * 2**16945
r = 29 * 1066001**849 - 1
d = 1 + 2675 * 2**17000 * lcm(*range(1, 321))
b = 16 * 1650572839673**541 // 3  # Zakiev v1.4.0
assert (digits(u), digits(r), digits(b)) == (5118, 5120, 6611)
assert u < r < 6170*d < 12196*d < 12220*d < 14561*d < 2**19937
total = 12196*d - r - 1
covered = 6026*d - 1
assert 49409 * total < 100000 * covered < 49410 * total
print("G29 wider band covers between 49.409% and 49.410% of the first G27 interval")
print("All of that interval and the entire wide band are below Zakiev's cutoff")
# Sloan gives a 6064-digit bound. Compare using only its digit count.
previous = 14561*d - 1
for n in (19937, 21701, 23209, 44497):
    lo = 2**n
    hi = 2718281828 * lo // 10**9
    assert previous < lo < hi
    assert (hi < 10**6063 if n == 19937 else lo > 10**6064)
    assert (hi < b if n in (19937, 21701) else lo > b)
    if n != 44497:
        assert lo < 2718 * lo // 1000 < hi  # G23 already covers this prefix
    print(f"2^{n}: {digits(lo)} to {digits(hi)} digits,",
          "below" if hi < b else "above", "Zakiev's endpoint")
    previous = hi
