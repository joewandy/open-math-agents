"""Individual prime-power rows and their exact, finite admissible masks."""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import InitVar, dataclass, field
from functools import lru_cache
from itertools import combinations
from math import isqrt, lcm, prod

from .word import Contract, SearchLimit, Selection, Word, integer


@lru_cache(maxsize=4096)
def small_prime(p: int) -> bool:
    integer(p, lower=2)
    if p > 2**32:
        raise SearchLimit("Supply a prime certificate above 2^32")
    return all(p % k for k in range(2, isqrt(p) + 1))


def certified_prime(p: int, tree: Mapping | None = None) -> bool:
    """Trial division for small p. For larger p require Lucas certificates."""
    verified: set[int] = set()

    def verify(n: int) -> bool:
        if n in verified:
            return True
        if n <= 2**32:
            return small_prime(n)
        if tree is None:
            raise SearchLimit("Missing Lucas certificate for a large prime")
        item = tree.get(str(n), tree.get(n))
        if not isinstance(item, (tuple, list)) or len(item) != 2:
            return False
        base, factors = item
        if type(base) is not int or not isinstance(factors, (tuple, list)):
            return False
        if any(type(t) is not int or not 2 <= t < n for t in factors):
            return False
        if prod(factors) != n - 1 or pow(base, n - 1, n) != 1:
            return False
        for t in set(factors):
            if not verify(t) or pow(base, (n - 1) // t, n) == 1:
                return False
        verified.add(n)
        return True

    return verify(integer(p, lower=2))


def _masks(p: int, sites: tuple[int, ...], weights: tuple[int, ...]) -> tuple[frozenset[int], ...]:
    if sum(weights) < p:
        # Every nonempty choice has a positive weight strictly less than p.
        return (frozenset(),)
    if len(sites) > 20:
        raise SearchLimit("Exact row enumeration limited to twenty sites")
    valid = []
    for length in range(len(sites) + 1):
        for ix in combinations(range(len(sites)), length):
            if sum(weights[j] for j in ix) % p == 0:
                valid.append(frozenset(sites[j] for j in ix))
    return tuple(valid)


# Keep large row domains out of the shared cache.
_cached_masks = lru_cache(maxsize=64)(_masks)


@dataclass(frozen=True, slots=True)
class PrimeRow:
    """With d = p^e, impose p | sum D/(i/d) over selected multiples of d.

    D is the lcm of all eligible cofactors, including any multiples of p.
    Unlike a modular inverse implementation, this handles lower powers too.
    """

    word: Word
    p: int
    e: int = 1
    certificate: InitVar[Mapping | None] = None
    sites: tuple[int, ...] = field(init=False)
    weights: tuple[int, ...] = field(init=False)
    denominator: int = field(init=False)

    def __post_init__(self, certificate: Mapping | None) -> None:
        if not certified_prime(self.p, certificate):
            raise ValueError("The prime row needs a proven prime")
        integer(self.e)
        # Avoid enormous exponentiation when the row is known to be empty.
        d = self.p**self.e if self.e < self.word.hi.bit_length() else self.word.hi + 1
        a, b = (self.word.lo - 1) // d + 1, self.word.hi // d
        if b - a + 1 > 4096:
            raise SearchLimit("Too many sites for a sparse prime row")
        divisors = range(a, b + 1)
        common = lcm(*divisors)
        object.__setattr__(self, "denominator", common)
        object.__setattr__(self, "sites", tuple(d * i for i in divisors))
        object.__setattr__(self, "weights", tuple(common // i for i in divisors))

    @property
    def contract(self) -> Contract:
        return Contract(
            self.word,
            "relaxation",
            "Membership on this complete row and one necessary congruence",
            "Coverage, all other rows, exact mass and the quotient",
            "Gap287.row_dvd in inputs/Exclusion.lean",
            () if self.word.exact else ("unit reciprocal mass",),
        )

    def accepts(self, selected: Iterable[int] | Selection) -> bool:
        members = self.word.selection(selected).members
        return self.accepts_members(members)

    def accepts_members(self, members: frozenset[int]) -> bool:
        return sum(w for i, w in zip(self.sites, self.weights) if i in members) % self.p == 0

    def masks(self) -> tuple[frozenset[int], ...]:
        enumerate_masks = _cached_masks if len(self.sites) <= 12 else _masks
        return enumerate_masks(self.p, self.sites, self.weights)

    def forced(self) -> dict[int, bool]:
        masks = self.masks()
        possible = frozenset.union(*masks)
        required = frozenset.intersection(*masks)
        return {i: i in required for i in self.sites if i in required or i not in possible}
