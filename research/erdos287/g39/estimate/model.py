"""A conditional estimate and its exact algebra. Never verifies an external theorem."""
import re
from fractions import Fraction as Q
from .affine import Limit, Row, axpy, dump, implication, number, solve, times

VARIABLE = re.compile(r"[A-Za-z][A-Za-z0-9_-]{0,47}", re.ASCII)


def require(test, message):
    if not test:
        raise ValueError(message)


def keys(data, required, optional=()):
    require(isinstance(data, dict) and set(required) <= data.keys() <= set(required) | set(optional),
            "Check the estimate fields. Required fields include " + ", ".join(required) + ".")


def label(value):
    require(isinstance(value, str) and bool(VARIABLE.fullmatch(value)), "Use short distinct identifiers.")
    return value


def text(value):
    require(isinstance(value, str) and 0 < len(value.strip()) <= 1024, "Expected nonempty text up to 1024 characters.")
    return value


def sequence(x, maximum=32):
    require(isinstance(x, list) and len(x) <= maximum, "Supply a bounded list.")
    return x


def names(x):
    entries = [label(i) for i in sequence(x, 64)]
    require(len(entries) == len(set(entries)), "Names must be unique.")
    return entries


def formula(expr, env):
    if type(expr) is not dict:
        expr = {"1": expr}
    require(len(expr) <= 64 and expr.keys() <= env.keys(), "Use only declared names and earlier steps.")
    result = {}
    for k, v in sorted(expr.items()):
        result = axpy(result, env[k], number(v))
    return result


def row(data, env):
    keys(data, ("name", "left", "op", "right"))
    name = label(data["name"])
    op = data["op"]
    require(op in ("<", "<=", ">", ">=", "="), "Expected an affine comparison.")
    delta = axpy(formula(data["left"], env), formula(data["right"], env), -1)
    if op in (">", ">="):
        delta = times(delta, -1)
    yield name, delta, op in ("<", ">")
    if op == "=":
        yield name + "/reverse", times(delta, -1), False


def premises(items):
    state, trace = {}, []
    for d in sequence(items):
        keys(d, ("name", "source", "revision", "expected", "status", "requires"))
        key = label(d["name"])
        refs = names(d["requires"])
        require(key not in state and set(refs) <= state.keys(), "Use an acyclic order of distinct premises.")
        require(text(d["revision"]) == text(d["expected"]), "Stale premise " + key + ".")
        require(d["status"] in ("open", "assumed", "inspected"), "Unsupported evidence status.")
        blockers = sorted({p for item in refs for p in state[item]} | ({key} if d["status"] != "inspected" else set()))
        state[key] = blockers
        trace.append(dict(name=key, source=text(d["source"]), revision=d["revision"],
                          requires=refs, reported=d["status"], unresolved=blockers))
    return state, trace


def transform(steps, env, unit):
    trace, blocked = [], set()
    for d in sequence(steps):
        keys(d, ("name", "kind"), ("value", "args", "factor", "loss", "direction"))
        key, kind = label(d["name"]), label(d["kind"])
        require(key not in env and key not in blocked, "Choose a new name for each transformation.")
        direction = d.get("direction", "forward")
        require(direction in ("forward", "reverse"), "Choose forward or reverse.")
        out = dict(name=key, kind=kind, direction=direction, input=d, status="checked")
        result = None
        if kind == "affine":
            keys(d, ("name", "kind", "value"), ("direction",))
            result = formula(d["value"], env)
        elif kind in ("product", "quotient", "power", "sum_bound"):
            fields = ("name", "kind", "args") + (("factor",) if kind == "power" else ())
            keys(d, fields, ("direction",))
            args = [formula(x, env) for x in sequence(d["args"], 12)]
            require(len(args) == (1 if kind == "power" else 2), "Incorrect number of arguments.")
            require(unit.startswith("log_") and len(unit) > 4, "These identities require one common logarithm base.")
            if kind == "power":
                result = times(args[0], number(d["factor"]))
            else:
                result = axpy(args[0], args[1], -1 if kind == "quotient" else 1)
            if kind == "sum_bound":
                out["loss"] = "Triangle inequality using a uniform bound per term and an upper bound on the count."
                out["conditional"] = True
        elif kind == "project":
            keys(d, ("name", "kind", "value", "loss"), ("direction",))
            out.update(loss=text(d["loss"]), conditional=True)
            result = formula(d["value"], env)
        else:
            out.update(status="unknown", reason="Unsupported transformation.")
        if result is not None:
            if direction == "reverse":
                out.update(status="unknown", reason="No inverse certificate supplied.")
            else:
                env[key] = result
                out["expanded"] = dump(result)
        if key not in env:
            blocked.add(key)
        trace.append(out)
    return trace, blocked


def compare(actual, theorem, quantifiers, unit, pins):
    keys(actual, (), ("dependencies", "support", "threshold"))
    keys(theorem, ("unit", "quantifiers", "requires"), ("dependencies", "support", "threshold", "inequalities"))
    items = []

    def issue(name, got, needed, ok):
        items.append(dict(name=name, actual=got, required=needed,
                          status="unknown" if ok is None else "matched" if ok else "mismatch"))

    issue("unit", unit, text(theorem["unit"]), unit == theorem["unit"])
    wanted = sequence(theorem["quantifiers"], 16)
    for x in wanted:
        require(isinstance(x, list) and len(x) == 2 and x[1] in ("fixed", "forall", "exists"),
                "Each quantifier needs a name and binding.")
        label(x[0])
    names([x[0] for x in wanted])
    issue("quantifier order", quantifiers, wanted, quantifiers == wanted)
    variables = {item[0] for item in quantifiers}
    for field in ("dependencies", "support"):
        a, b = actual.get(field, {}), theorem.get(field, {})
        require(isinstance(a, dict) and isinstance(b, dict) and len(a.keys() | b.keys()) <= 32,
                "Supply named restrictions.")
        for key in sorted(a.keys() | b.keys()):
            x = names(a[key]) if key in a else None
            y = names(b[key]) if key in b else None
            if field == "dependencies":
                require(set(x or []) <= variables and set(y or []) <= {v[0] for v in wanted},
                        "A dependency uses an undeclared variable.")
            else:
                require(x != [] and y != [], "An empty support is not evidence of applicability.")
            issue(field + "/" + label(key), x, y, None if x is None or y is None else set(x) <= set(y))
    if "threshold" in theorem or "threshold" in actual:
        lo, needed = actual.get("threshold"), theorem.get("threshold")
        issue("starting point", lo, needed, None if lo is None or needed is None else number(lo) >= number(needed))
    for ref in names(theorem["requires"]):
        issue("premise/" + ref, pins.get(ref), "inspected pin", True if pins.get(ref) == [] else None)
    return items


def calculate(data, operation="explain", *, max_steps=15000):
    keys(data, ("version", "expression", "unit", "variables"),
         ("domain", "steps", "premises", "actual", "theorem", "goals", "budgets"))
    require(type(data["version"]) is int and data["version"] == 1, "Expected math-estimate v1.")
    require(operation in ("match", "transform", "bound", "explain"), "Unknown operation.")
    require(type(max_steps) is int and 0 <= max_steps <= 30000, "Use 0 to 30000 elimination steps.")
    unit = text(data["unit"])
    pins, history = premises(data.get("premises", []))
    env, prefix, constraints = {"1": {"1": Q(1)}}, [], []
    for var in sequence(data["variables"], 16):
        keys(var, ("name", "quantifier"), ("lower", "upper"))
        name, q = label(var["name"]), var["quantifier"]
        require(name not in env and q in ("forall", "exists", "fixed"), "Invalid declaration.")
        env[name] = {name: Q(1)}
        prefix.append([name, q])
        for key, op in (("lower", ">="), ("upper", "<=")):
            if key in var:
                constraints.append(dict(name=name + ("-lo" if op == ">=" else "-hi"),
                                        left={name: 1}, op=op, right=var[key]))
    variables = sorted(env.keys() - {"1"})
    constraints.extend(sequence(data.get("domain", []), 64))
    rows = {}
    for d in constraints:
        for name, left, strict in row(d, env):
            require(name not in rows, "Use distinct constraint names.")
            rows[name] = Row(left, strict, {name: Q(1)})
    transforms, blocked = transform(data.get("steps", []), env, unit)
    theorem = data.get("theorem")
    require(("theorem" in data) == ("actual" in data), "Supply both the theorem and its proposed application.")
    matches = compare(data["actual"], theorem, prefix, unit, pins) if "theorem" in data else []
    targets, bounds = [], []
    for group, items in (("theorem", (theorem or {}).get("inequalities", [])), ("goal", data.get("goals", []))):
        for item in sequence(items):
            targets.extend((group, *parts) for parts in row(item, env))
    charges = []
    for d in sequence(data.get("budgets", []), 10):
        keys(d, ("name", "terms", "ceiling", "limit"))
        name = label(d["name"])
        limit = number(d["limit"])
        require(limit >= 0 and unit.startswith("log_") and len(unit) > 4, "Use a nonnegative limit and logarithmic costs.")
        total = Q()
        terms = sequence(d["terms"], 12)
        require(terms, "An error budget needs at least one term.")
        for i, term in enumerate(terms):
            keys(term, ("cost", "count", "constant"))
            c = number(term["constant"])
            require(c > 0, "Use positive absolute constants.")
            total += c
            power = axpy(formula(term["cost"], env), formula(term["count"], env))
            targets.append(("budget", name + "/" + str(i), axpy(power, formula(d["ceiling"], env), -1), False))
        charges.append(dict(name=name, total=str(total), limit=str(limit),
                            status="checked" if total <= limit else "unknown",
                            reason="This check adds the constants at a common exponent."))
    require(len({(g, n) for g, n, _, _ in targets}) == len(targets), "Use distinct target names.")
    budget = [max_steps]
    scope = {"status": "unknown"}
    if blocked:
        scope["reason"] = "Some requested transformations lack justified definitions."
    else:
        try:
            feasible, witness = solve(rows, variables, budget)
            if feasible:
                scope = dict(status="nonempty", point={k: str(v) for k, v in sorted(witness.items())})
            else:
                scope = dict(status="empty", certificate=dump(witness))
        except Limit as reason:
            scope["reason"] = str(reason)
    for group, name, expr, strict in targets:
        attempt = dict(group=group, name=name, left=dump(expr), op="<" if strict else "<=", right=0)
        if scope["status"] != "nonempty" or (group == "theorem" and theorem["unit"] != unit):
            attempt.update(status="unknown", reason="Check the domain and units first.")
        else:
            try:
                attempt.update(implication(rows, variables, budget, expr, strict))
            except Limit as reason:
                attempt.update(status="unknown", reason=str(reason))
        bounds.append(attempt)
    unresolved = [p for p, issues in pins.items() if issues]
    blockers = [i["name"] for i in matches + transforms + bounds + charges if i["status"] in ("mismatch", "unknown")]
    if scope["status"] != "nonempty":
        blockers.append("domain")
    details = dict(operation=operation, expression=text(data["expression"]), unit=unit, quantifiers=prefix,
                   domain=scope, evidence=history, steps=transforms, matches=matches, bounds=bounds, budgets=charges,
                   unresolved=unresolved, blockers=blockers, remaining=max(0, budget[0]),
                   scope="Conditional algebra over the declared real domain and supplied metadata only. "
                         "Pins, analytic assumptions, support descriptions and existential witnesses need separate review.")
    details["status"] = ("mismatch" if any(i["status"] == "mismatch" for i in matches + bounds)
                         else "inconclusive" if unresolved or blockers or not (matches or transforms or bounds)
                         else "checked")
    if operation == "explain":
        details["trace"] = [dict(name=r["name"], needs=r["requires"], unresolved=r["unresolved"]) for r in history]
    return details
