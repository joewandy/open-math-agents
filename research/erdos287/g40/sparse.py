"""Exact finite row projections. The analytic preparation and lift are separate.

Input scale in the proof is enormous. Small instances allow selected rows,
the ordinary reciprocal sum and the target to be varied for falsification.
No analytic lift is automatically applied to a small instance.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, lcm


def subsets(values, cap=None):
    values = sorted(values)
    for k in range(1 + (len(values) if cap is None else min(len(values), cap))):
        yield from map(frozenset, combinations(values, k))


def mass(values):
    return sum((Fraction(1, n) for n in values), Fraction())


def prime(n):
    return n >= 2 and all(n % u for u in range(2, isqrt(n) + 1))


def row_sites(m, N, p):
    return frozenset(range(((m + p - 1) // p) * p, N + 1, p))


def misses(m, N, selected):
    return frozenset(n for n in range(m, N) if n not in selected and n+1 not in selected)


@dataclass(frozen=True)
class State:
    sites: frozenset
    total: Fraction
    full_ordinary: Fraction

    def direct(self, target):
        return self.total == target

    def margin(self, target, eps):
        return self.full_ordinary >= target + eps


class Transfer:
    def __init__(self, m, N, primes):
        self.m, self.N = m, N
        if not 2 <= m <= N:
            raise ValueError("Use positive denominators above one in increasing order")
        self.endpoints = frozenset((m, N))
        self.I = frozenset(range(m, N+1))
        self.rows = {}
        for p in primes:
            if not prime(p) or p*p <= N or p > N or p in self.rows:
                raise ValueError("Use distinct primes above the square root through N")
            if sites := row_sites(m, N, p):
                self.rows[p] = sites
        self.T = frozenset().union(*self.rows.values())
        self.J = self.I - self.T
        self.contacts = tuple(n for n in sorted(self.T) if n+1 in self.T)
        # The lcm of the actual cofactors is enough in place of B.
        self.B = lcm(*(n // p for p, sites in self.rows.items() for n in sites))
        self.words = {p: self.catalogue(p) for p in self.rows}
        self.full = mass(self.J)

    def catalogue(self, p):
        B = self.B
        if B % p == 0:
            raise ArithmeticError("Nonunit scale")
        costs = {n: B // (n // p) for n in self.rows[p]}
        return tuple((a // p, C) for C in subsets(costs)
                     if (a := sum(costs[n] for n in C)) % p == 0)

    def orientations(self, omitted):
        O = frozenset(omitted)
        if O - self.J:
            raise ValueError("An ordinary omission must be outside all declared rows")
        if O & self.endpoints or any(n+1 in O for n in O):
            return
        demand = (self.T & self.endpoints) | frozenset(
            n for n in self.T if n-1 in O or n+1 in O)
        for bits in product((0, 1), repeat=len(self.contacts)):
            yield demand | frozenset(i+b for i, b in zip(self.contacts, bits, strict=True))

    def local_product(self, demand):
        # Boolean convolution, recording a witness at each attainable exponent.
        poly = {0: frozenset()}
        for p, sites in self.rows.items():
            pins = sites & demand
            factor = {a: C for a, C in self.words[p] if pins <= C}
            if not factor:
                return {}
            nxt = {}
            for b, old in poly.items():
                for a, C in factor.items():
                    nxt.setdefault(a+b, old | C)
            poly = nxt
        return poly

    def transfer(self, omitted, grid):
        O = frozenset(omitted)
        if grid < 1 or grid % self.B or any(grid % p == 0 for p in self.rows):
            raise ValueError("A grid must contain the cofactor scale and omit the row primes")
        ordinary = self.J - O
        r = self.full - mass(O)
        if (r * grid).denominator != 1:
            return {}
        answers = {}
        for demand in self.orientations(O):
            for b, Y in self.local_product(demand).items():
                t = Fraction(b, self.B)
                answers[r+t] = State(ordinary | Y, r+t, self.full+t)
        return answers

    @classmethod
    def all_short(cls, m, N, A):
        if A*A >= N:
            raise ValueError("Short cofactors must be below the square root")
        return cls(m, N, [p for p in range(N // A + 1, N + 1) if prime(p)])

    def find(self, grid, budget, target=Fraction(1), margin=None):
        """Return an actual witness, or a repair condition only if explicitly enabled."""
        for O in subsets(self.J - self.endpoints, budget):
            table = self.transfer(O, grid)
            if target in table:
                return "direct", O, table[target]
            if margin is not None and table:
                best = table[max(table)]
                if best.margin(target, margin):
                    return "repair prerequisite", O, best
        return None
