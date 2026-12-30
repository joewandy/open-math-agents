"""Compare the conditional forced-site test against every G27 contact beyond R."""

from pathlib import Path
from math import gcd
from functools import lru_cache

R = 29 * 1066001**849 - 1
for j, row in enumerate(
    Path(__file__).resolve().with_name("links.txt").read_text().splitlines(), 1
):
    p, e, a, b, cap = map(int, row.split())
    t = p**e
    # q=a*t+1 remains absent by the two-cofactor criterion up to 2.71828*a*t
    end = 271828 * a * t // 100000
    if end <= R:
        continue
    mask = (1 << p) - 1

    @lru_cache(None)
    def ok(k, c):
        assert c < a <= k < p
        A = 1
        y = p - pow(a, -1, p)
        for i in range(c + 1, k + 1):
            if i == a:
                continue
            x = pow(i, -1, p)
            A |= ((A << x) & mask) | (A >> (p - x))
            if A >> y & 1:
                return True
        return False

    points = (
        {R + 1, end + 1}
        | {k * t for k in range(1, 3 * a + 1)}
        | {(k * t * 100000 + 13532) // 13533 for k in range(1, a)}
    )
    points = sorted(x for x in points if R < x <= end + 1)
    fails = []
    for lo, hi in zip(points, points[1:]):
        k, c = lo // t, lo * 13533 // (100000 * t)
        if not ok(k, c):
            fails.append((k, c))
    print("link", j, "segments", len(points) - 1, "further conflicts", fails)
