"""Exact rational enclosure of both nonnegative G41 transfer moments.

Use a separate cell partition and integrate power-series polynomials
by exact simplex monomials. All coordinates are scaled by 6000.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import pairwise, product
from math import factorial

SCALE = 6000
START = 72  # .012
WIDTH = 2700  # .450
ORDER = 12
FACTORIAL = [factorial(k) for k in range(3 * ORDER + 6)]


def clip(poly, halfspace):
    """Clip a convex polygon with exact integer vertex checks."""
    if not poly:
        return []
    out = []
    for a, b in pairwise(poly + poly[:1]):
        fa, fb = halfspace(a), halfspace(b)
        if fa >= 0:
            out.append(a)
        if fa * fb < 0:
            coords = [fa * y - fb * x for x, y in zip(a, b)]
            assert all(c % (fa - fb) == 0 for c in coords)
            out.append(tuple(c // (fa - fb) for c in coords))
    return out


def cells(dimension):
    """Include the facets of measure zero on both adjacent pieces."""
    small = [12, 18, 27, 40, 60, 90, 135, 202, 303]
    if dimension == 1:
        for a, b in pairwise(small + [454, 462, 500]):
            yield [(6 * a, SCALE - 6 * a), (6 * b, SCALE - 6 * b)]
        return
    simplex = [(SCALE, 0, 0), (0, SCALE, 0), (0, 0, SCALE)]
    triangle = clip(clip(simplex, lambda t: t[1] - t[0]), lambda t: t[2] - t[1])
    # On x <= y <= z and z <= .526 one has y >= .237 and z >= 1/3.
    cuts = [small + [334], [237, 355, 462, 500], [333, 462, 526]]
    for box in product(*(pairwise(axis) for axis in cuts)):
        polygon = triangle
        for i, (low, high) in enumerate(box):
            polygon = clip(polygon, lambda t: t[i] - 6 * low)
            polygon = clip(polygon, lambda t: 6 * high - t[i])
        for i in range(1, len(polygon) - 1):
            yield [polygon[0], polygon[i], polygon[i + 1]]


def linear(poly, values):
    """Multiply an integer polynomial by an affine form on a simplex."""
    out = defaultdict(int)
    for (i, j), q in poly.items():
        out[i, j] += q * values[0]
        out[i + 1, j] += q * (values[1] - values[0])
        if len(values) == 3:
            out[i, j + 1] += q * (values[2] - values[0])
    return out


def volume(poly, dim):
    """Integrate on [0,1] or u,v >= 0 with u + v <= 1."""
    total = 0
    for (i, j), q in poly.items():
        total += q * FACTORIAL[i] * FACTORIAL[j] * (FACTORIAL[-1] // FACTORIAL[i + j + dim])
    return Fraction(total, FACTORIAL[-1])


def integral(cell, b):
    dim = len(cell) - 1
    a, c = cell[:2]
    jac = c[0] - a[0]
    if dim == 2:
        d = cell[2]
        jac = abs(jac * (d[1] - a[1]) - (c[1] - a[1]) * (d[0] - a[0]))
    assert jac >= 0
    scores = [sum(min(WIDTH, x - START) for x in vertex) - dim * WIDTH for vertex in cell]
    assert all(0 <= s <= WIDTH for s in scores)
    assert all(sum(t) == SCALE and min(t) >= START for t in cell)
    poly = {(0, 0): 1}
    for _ in range(b):
        poly = linear(poly, scores)
    denominator = WIDTH**b
    for column in zip(*cell):
        top, bottom = max(column), min(column)
        assert 2 * top <= 3 * bottom
        assert top <= WIDTH + START or bottom >= WIDTH + START
        complement = tuple(top - x for x in column)
        initial = poly
        # Horner expansion of sum (top-x)^j top^(ORDER-1-j).
        for j in range(1, ORDER):
            poly = linear(poly, complement)
            for key, q in initial.items():
                poly[key] += top**j * q
        denominator *= top**ORDER
    return volume(poly, dim) * (SCALE * jac) / denominator, Fraction(jac, SCALE**dim * factorial(dim))


def enclosure(value):
    scale = 10**10
    return value * scale // 1, -(-value * scale // 1)


def main():
    assert __debug__
    geom = Fraction(3**ORDER, 3**ORDER - 1)
    for b, cap in [(1, Fraction(24903, 10000)), (2, Fraction(18746, 10000))]:
        lo = hi = Fraction(1)
        for dim in (1, 2):
            pieces = [integral(cell, b) for cell in cells(dim)]
            lower = sum(value for value, _ in pieces)
            area = sum(a for _, a in pieces)
            # Full ordered simplex with all sizes >= .012, less z >= .526.
            expected = Fraction(488, 1000) if dim == 1 else (
                Fraction(964, 1000)**2 / 12 - Fraction(450, 1000)**2 / 4
            )
            assert area == expected
            upper = lower * geom**(dim + 1)
            print("power", b, "factors", dim + 1, "cells", len(pieces), "area", area)
            lo += lower
            hi += upper
        print("power", b, "integer bounds scaled by 10^10", enclosure(lo)[0], enclosure(hi)[1])
        assert 1 < lo <= hi < cap


if __name__ == "__main__":
    main()
