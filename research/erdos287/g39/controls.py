"""First-pass deterministic controls and replay. No theorem is accepted by these tests."""
from copy import deepcopy
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from estimate.model import calculate
from estimate.affine import solve, Row, replay


def expect(status, packet, operation="explain", **options):
    try:
        result = calculate(packet, operation, **options)
    except ValueError as error:
        if status != "invalid":
            raise
        print("invalid", str(error))
        return
    print(operation, result["status"], result["blockers"], result["unresolved"])
    assert result["status"] == status
    return result


def data():
    return dict(version=1, expression="Mean discrepancy of the prime and two moduli", unit="log_x",
                variables=[dict(name="q", quantifier="forall", lower=0, upper=".019"),
                           dict(name="t", quantifier="forall", lower=0, upper=".553004")],
                actual=dict(support=dict(fixed=["reduced"], main=["rational"], auxiliary=["split"]),
                            dependencies=dict(gamma=["q"], lam=["t"])),
                theorem=dict(unit="log_x", quantifiers=[["q","forall"],["t","forall"]],
                             support=dict(fixed=["one"], main=["rational"], auxiliary=["split"]),
                             dependencies=dict(gamma=["q"],lam=["t"]), requires=[],
                             inequalities=[dict(name="main",left={"t":1},op="<=",right=".54"),
                                           dict(name="aux",left={"q":1},op="<=",right="1/1600")]))


def main():
    d = data()
    r = expect("mismatch", d, "match")
    assert r["blockers"] == ["support/fixed","main","aux"]
    print("projected Peng compatibility", [(x["name"], x["counterexample"]) for x in r["bounds"]])
    d["theorem"]["support"]["fixed"] = ["reduced"]
    d["variables"][0]["upper"] = "1/1600"
    d["variables"][1]["upper"] = ".54"
    expect("checked",d)
    d["actual"]["dependencies"]["lam"].append("q")
    expect("mismatch",d)
    d.pop("actual")
    d.pop("theorem")
    d["steps"]=[dict(name="volume",kind="product",args=[{"t":1},{"q":1}]),
                dict(name="norm",kind="power",args=[{"volume":1}],factor="1/2"),
                dict(name="rest",kind="quotient",args=[{"volume":1},{"norm":1}])]
    d["goals"]=[dict(name="identity",left={"rest":1},op="=",right={"norm":1})]
    d["budgets"]=[dict(name="total",limit="3/2",ceiling=".540625",terms=[
        dict(cost={"norm":1},count={"rest":1},constant=1),
        dict(cost={"t":1},count={"q":1},constant=".5")])]
    r=expect("checked",d,"bound")
    print("exact error trace",r["bounds"][-1])
    d["budgets"][0]["limit"]="1.499"
    expect("inconclusive",d,"bound")
    del d["budgets"]
    d["goals"][0]["op"]="<"
    expect("mismatch",d,"bound")
    d["goals"][0]["op"]="<="
    expect("inconclusive",d,max_steps=0)
    d["variables"][0]["lower"]=1
    assert expect("inconclusive",d)["domain"]["status"]=="empty"
    d["variables"][0]["lower"]=0
    d["steps"].append(dict(name="discard",kind="project",value={"q":1},loss="main length",direction="reverse"))
    expect("inconclusive",d,"transform")
    d["steps"][-1]=dict(name="unsupported",kind="provePrimeDistribution")
    expect("inconclusive",d,"transform")
    d["steps"].pop()
    ref=dict(name="block",source="paper",revision="r7",expected="r7",status="open",requires=[])
    d["premises"]=[ref,dict(ref,name="transfer",requires=["block"],status="inspected")]
    assert expect("inconclusive",d)["trace"][-1]["unresolved"]==["block"]
    ref["revision"]="r8"
    expect("invalid",d)
    ref.update(revision="r7",requires=["transfer"])
    expect("invalid",d)
    q1=dict(version=1,expression="Omitted pair in a list",unit="index",
            variables=[dict(name="list",quantifier="forall"),dict(name="pair",quantifier="exists")],
            actual=dict(dependencies=dict(witness=["list"])),
            theorem=dict(unit="index",quantifiers=[["pair","exists"],["list","forall"]],
                         dependencies=dict(witness=[]),requires=[]))
    expect("mismatch",q1,"match")
    # Each row misses a pair within the identical span, but no pair works for both rows.
    spans=[{2,5,6,7,8},{2,3,4,5,8}]
    choices=[{i for i in range(min(s),max(s)) if not {i,i+1}&s} for s in spans]
    assert all(choices) and not set.intersection(*choices)
    print("order control only, no reciprocal condition",choices)
    r = data()
    r["theorem"]["support"]=dict(r["actual"]["support"], direct=["unmarked"])
    r["actual"]["support"]["direct"]=["unmarked","markedLower","markedUpper"]
    assert "support/direct" in expect("mismatch",r,"match")["blockers"]
    # Replaying a fabricated contradiction must fail.
    a = Row({"x":Q(1)}, False, {"a":Q(1)})
    assert not replay({"a":a},{"a":Q(1)})
    count=0
    for i in range(-3,4):
        for j in range(-3,4):
            for left in (False,True):
                for right in (False,True):
                    rows = dict(a=Row({"x":-Q(1),"1":Q(i)},left,{"a":Q(1)}),
                                b=Row({"x":Q(1),"1":-Q(j)},right,{"b":Q(1)}))
                    feasible, cert=solve(rows,["x"],[100])
                    assert feasible == (i<j or (i==j and not(left or right)))
                    if not feasible:
                        assert replay(rows,cert)
                    count+=1
    print("strict interval controls",count)
    assert Q(999,1000)**2/Q(1001,1000) > Q(997,1000)
    assert Q(67,1000)*225-Q(1001,1000)*15 == Q(3,50)
    print("one-pair lower margin, T>=15",Q(3,50))
    print("control suite passed")


if __name__ == "__main__":
    main()
