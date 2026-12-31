"""Reversed upper slots. Integer units of 1e-6, doubled for interval ends."""
from collections import Counter

A, B, E = 899800, 569860, 24990
L, H = 33000, 225020
D = (1000000 + A - 2 * B) // 3
T = D + A - 2 * B + 2 * E
assert (D, T) == (253360, 63420) and T > 2 * E and 9 * T >= B
counts = Counter()


def covers(items):
    intervals = []
    for mask in range(1 << len(items)):
        s = r = 0
        possible = {0}
        for i, p in enumerate(items):
            if mask & (1 << i):
                s += p
            else:
                r += p
                for _ in range(2):
                    possible |= {d + p for d in possible if d + p <= D}
        f = 2 * r - max(possible)
        top = min(2 * (B - r), A - f)
        if 2 * s <= top:
            intervals.append((2 * (s - E), top))
    right = 2 * L
    for lo, hi in sorted(intervals):
        if lo > right:
            return False
        right = max(right, hi)
        if right >= 2 * H:
            return True
    return False


def check(low, high):
    counts["nodes"] += 1
    l, h = low[:], high[:]
    for i in range(4, -1, -1):
        l[i] = max(l[i], l[i + 1])
    for i in (0, 2, 4):
        if sum(l[:i]) + 3 * l[i] > B:
            counts["empty"] += 1
            return
        for j in range(i + 1):
            n = 3 + i - j
            h[i] = min(h[i], (B - sum(l[:j]) + n - 1) // n)
    for i in range(1, 6):
        h[i] = min(h[i], h[i - 1])
    if any(a > b for a, b in zip(l, h)):
        counts["empty"] += 1
        return
    prefix = [x for x in h if x > T]
    if covers(prefix):
        counts["covered"] += 1
        return
    width, neg_i = max((h[i] - l[i], -i) for i in range(len(prefix)))
    if width <= 1:
        raise ValueError((l, h))
    i = -neg_i
    m = l[i] + width // 2
    check(l, h[:i] + [m] + h[i + 1:])
    check(l[:i] + [m] + l[i + 1:], h)


check([0] * 6, [B] * 6)
print("b u tau threshold eta w_min w_max (millionths)")
print(B, D, T - 2 * E, T, E, L, H)
print("nodes empty covered")
print(counts["nodes"], counts["empty"], counts["covered"])
