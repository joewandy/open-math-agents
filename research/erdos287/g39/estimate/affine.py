"""Bounded exact elimination over the reals with a replayable contradiction or point."""
from dataclasses import dataclass
from fractions import Fraction as Q
import re


class Limit(Exception):
    """This query has no verdict."""


def number(value):
    if type(value) not in (int, str) or not re.fullmatch(r"-?(?:\d+(?:\.\d+|/[1-9]\d*)?|\.\d+)", str(value), re.ASCII):
        raise ValueError("Use an integer or a rational string, without floats.")
    if len(str(value)) > 72:
        raise ValueError("The literal is too large.")
    return Q(value)


def checked(value):
    if value.numerator.bit_length() > 512 or value.denominator.bit_length() > 512:
        raise Limit("rational size limit")
    return value


def axpy(a, b, scale=Q(1)):
    result = dict(a)
    for k, v in b.items():
        r = checked(result.get(k, Q()) + scale * v)
        if r:
            result[k] = r
        else:
            result.pop(k, None)
    return result


def times(a, scale):
    return axpy({}, a, scale)


def dump(a):
    return {k: str(v) for k, v in sorted(a.items()) if v}


def at(a, point):
    return sum((v if k == "1" else v * point[k]) for k, v in a.items())


@dataclass
class Row:
    """left <= 0, or left < 0 if strict. Every multiplier is nonnegative."""
    left: dict
    strict: bool
    proof: dict

    def scaled(self, w):
        if w <= 0:
            raise ValueError("A row multiplier must be positive.")
        return Row(times(self.left, w), self.strict, times(self.proof, w))

    def plus(self, other):
        return Row(axpy(self.left, other.left), self.strict or other.strict, axpy(self.proof, other.proof))

    def holds(self, point):
        return at(self.left, point) < 0 if self.strict else at(self.left, point) <= 0


def replay(rows, certificate):
    proof = Row({}, False, {})
    for name, w in certificate.items():
        proof = proof.plus(rows[name].scaled(w))
    return proof.left.keys() <= {"1"} and not proof.holds({})


def solve(original, names, budget):
    """Return either a feasible rational point or an infeasibility certificate."""
    stack = []
    free = set(names)
    rows = list(original.values())
    while True:
        budget[0] -= len(rows) + 1
        if budget[0] < 0:
            raise Limit("elimination budget")
        distinct = {}
        for row in rows:
            vs = sorted(row.left.keys() - {"1"})
            if not vs:
                if not row.holds({}):
                    if not replay(original, row.proof):
                        raise ValueError("The elimination trace did not replay.")
                    return False, row.proof
                continue
            reduced = row.scaled(1 / abs(row.left[vs[0]]))
            key = tuple((k, reduced.left[k]) for k in vs)
            old = distinct.get(key)
            if old is None or (old.left.get("1", 0), old.strict) < (reduced.left.get("1", 0), reduced.strict):
                distinct[key] = reduced
        if not free:
            if distinct:
                raise ValueError("A variable is outside the declared scope.")
            break
        rows = list(distinct.values())

        def cost(v):
            pos = sum(r.left.get(v, 0) > 0 for r in rows)
            neg = sum(r.left.get(v, 0) < 0 for r in rows)
            return (pos * neg, -(pos + neg), v)

        pivot = min(free, key=cost)
        free.remove(pivot)
        pos, neg, rest = [], [], []
        for r in rows:
            a = r.left.get(pivot)
            if a:
                (pos if a > 0 else neg).append(r.scaled(1 / abs(a)))
            else:
                rest.append(r)
        if len(pos) * len(neg) + len(rest) > min(2048, budget[0]):
            raise Limit("elimination budget")
        stack.append((pivot, pos, neg))
        rows = rest + [p.plus(n) for p in pos for n in neg]
    point = {}
    for pivot, pos, neg in reversed(stack):
        point[pivot] = Q()
        hi = min((-at(r.left, point) for r in pos), default=None)
        lo = max((at(r.left, point) for r in neg), default=None)
        if hi is None:
            value = Q() if lo is None else lo + 1
        else:
            value = hi - 1 if lo is None else (hi + lo) / 2
        point[pivot] = checked(value)
    if not all(row.holds(point) for row in original.values()):
        raise ValueError("The reconstructed point failed an original constraint.")
    return True, point


def implication(rows, names, budget, expression, strict):
    """Check a real affine inequality by refuting its negation on a known nonempty domain."""
    enlarged = {**rows, "!goal": Row(times(expression, -1), not strict, {"!goal": Q(1)})}
    feasible, trace = solve(enlarged, names, budget)
    if feasible:
        return dict(status="mismatch", counterexample={k: str(v) for k, v in sorted(trace.items())})
    return dict(status="checked", certificate=dump(trace))
