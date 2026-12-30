"""Enumerate full masks by combining two disjoint halves of each row."""

from collections import defaultdict
from math import gcd
from math287 import Word, PrimeRow


def masks(row):
    """Two disjoint halves, keeping every representative of each residue."""
    p, K = row.p, len(row.sites)
    assert 0 < K <= 34 and gcd(row.denominator, p) == 1

    def values(weights):
        residues = [0]
        for w in weights:
            residues += [(r+w) % p for r in residues]
        return residues

    table = defaultdict(list)
    h = K // 2
    for bits, residue in enumerate(values(row.weights[:h])):
        table[residue].append(bits)
    for bits, residue in enumerate(values(row.weights[h:])):
        for first in table.get(-residue % p, ()):
            yield first | (bits << h)


def bits(mask):
    return [i+1 for i in range(mask.bit_length()) if mask >> i & 1]
