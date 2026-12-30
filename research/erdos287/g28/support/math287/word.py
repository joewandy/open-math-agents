"""A single quantified selection and explicit, checked witness identities.

No interval here is materialized. The length of an explicit selection
determines the cost of the membership, mass and coverage checks.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import KW_ONLY, dataclass, replace
from fractions import Fraction
from itertools import pairwise
from typing import Literal


class TransferError(ValueError):
    """An inference is not licensed by the available translation."""


class SearchLimit(RuntimeError):
    """A finite search was refused or exhausted. No truth value follows."""


def integer(value: int, *, lower: int = 1) -> int:
    if type(value) is not int or value < lower:
        raise ValueError("Expected an integer in the required range")
    return value


@dataclass(frozen=True, slots=True)
class Word:
    """Endpoints are mandatory. Flags can remove full requirements in variants."""

    lo: int
    hi: int
    witness: str = "S"
    _: KW_ONLY
    exact: bool = True
    cover: bool = True

    def __post_init__(self) -> None:
        integer(self.lo, lower=2)
        integer(self.hi, lower=self.lo + 1)
        if type(self.witness) is not str or not self.witness.strip():
            raise ValueError("Name the selection")
        if type(self.exact) is not bool or type(self.cover) is not bool:
            raise ValueError("Use explicit Boolean requirements")

    def site(self, i: int) -> int:
        if integer(i, lower=self.lo) > self.hi:
            raise ValueError("Site above the upper endpoint")
        return i

    def require_same(self, other: Word) -> None:
        if self != other:
            raise TransferError("Intervals, hypotheses and witness IDs must all agree")

    def selection(self, values: Iterable[int] | Selection) -> Selection:
        if isinstance(values, Selection):
            self.require_same(values.word)
            return values
        return Selection(self, values)

    def accepts(self, values: Iterable[int] | Selection) -> bool:
        try:
            selection = self.selection(values)
        except TransferError:
            raise
        except ValueError:
            return False
        return (
            self.lo in selection.members
            and self.hi in selection.members
            and (not self.cover or not selection.misses)
            and (not self.exact or selection.mass == 1)
        )


@dataclass(frozen=True, slots=True, init=False)
class Selection:
    """An explicit assignment. It need not satisfy any target constraint."""

    word: Word
    members: frozenset[int]

    def __init__(self, word: Word, values: Iterable[int]):
        members = set()
        for i in values:
            if word.site(i) in members:
                raise ValueError("A denominator may occur only once")
            members.add(i)
        object.__setattr__(self, "word", word)
        object.__setattr__(self, "members", frozenset(members))

    @property
    def mass(self) -> Fraction:
        return sum((Fraction(1, i) for i in self.members), Fraction())

    @property
    def misses(self) -> int:
        # Add virtual selections just outside the interval, so this remains
        # correct even when the first or last real site was left out.
        with_guards = [self.word.lo - 1, *sorted(self.members), self.word.hi + 1]
        return sum(max(0, b - a - 2) for a, b in pairwise(with_guards))

    def project(self, sites: Iterable[int]) -> Projection:
        return Projection(self, frozenset(sites))


@dataclass(frozen=True, slots=True)
class Projection:
    """Membership facts plus provenance. Two separately possible lists cannot be joined."""

    source: Selection
    sites: frozenset[int]

    def __post_init__(self) -> None:
        object.__setattr__(self, "sites", frozenset(self.source.word.site(i) for i in self.sites))

    @property
    def selected(self) -> frozenset[int]:
        return self.sites & self.source.members

    def join(self, other: Projection) -> Projection:
        if self.source != other.source:
            raise TransferError("The projections came from different assignments")
        return self.source.project(self.sites | other.sites)

    @property
    def contract(self) -> Contract:
        return Contract(
            self.source.word,
            "relaxation",
            "Membership on the projected sites",
            "Unprotected sites and global feasibility",
            "Membership restriction from an explicit source assignment",
        )

    @property
    def repair_contract(self) -> Contract:
        return Contract(
            self.source.word,
            "restriction",
            "The original conditions and the prescribed coordinates",
            "Completions that alter any protected bit",
            "Direct validation of the new selection. It may be a different list.",
        )

    def recover(self, values: Iterable[int] | Selection) -> Selection:
        """Check that the supplied assignment really is the source."""
        if self.source.word.selection(values) != self.source:
            raise TransferError("This is a different selection")
        return self.source

    def lift(self, values: Iterable[int] | Selection, *, witness: str) -> Selection:
        """Find a new valid completion, protecting just these bits."""
        original = self.source.word
        if witness == original.witness:
            raise TransferError("Use a fresh ID for an existential completion")
        target = replace(original, witness=witness)
        candidate = target.selection(values)
        if not target.accepts(candidate) or candidate.members & self.sites != self.selected:
            raise TransferError("No valid lift with the protected bits was supplied")
        return candidate


@dataclass(frozen=True, slots=True)
class Contract:
    """Logical direction is separate from reconstructing this particular witness.

    Contracts describe trusted adapter code. Never accept client-authored
    metadata as proof of transfer.
    """

    word: Word
    relation: Literal["equivalence", "relaxation", "restriction", "heuristic"]
    preserves: str
    discards: str
    basis: str
    obligations: tuple[str, ...] = ()
    same_selection: bool = False

    def require(self, direction: Literal["forward", "reverse"], *, identity: bool = False) -> None:
        if self.obligations:
            raise TransferError("Missing hypotheses: " + ", ".join(self.obligations))
        allowed = {"forward": {"equivalence", "relaxation"}, "reverse": {"equivalence", "restriction"}}
        if direction not in allowed or self.relation not in allowed[direction]:
            raise TransferError("This direction of inference is unavailable")
        if identity and not self.same_selection:
            raise TransferError("The original witness cannot be recovered from the view")
