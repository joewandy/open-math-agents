"""Verify affine exponent implications from continuous length hypotheses, not the analytic premises."""
import sys
from pathlib import Path
import json
import hashlib
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'g39'))
from ledger import var,test,make,calculate,type_one,type_two

def amended():
    a=type_one(True)
    a["variables"][1]["upper"]=".185001"
    next(t for t in a["goals"] if t["name"]=="dualPositive")["right"]=".008"
    a["variables"][0]["upper"]=".025"
    for t in a["domain"]:
        if t["right"]==".591":t["right"]=".57452"
    yield 'smooth',a
    a=type_two("G35")
    a["variables"][0]["upper"]=".025"
    a["variables"][-1]["upper"]="1"
    a["domain"]=a["domain"][:-4]+[
        test("beta",{"d":1,"f":1,"n":1,"theta":-1},"<=",".57452"),
        test("capacityA",{"d":1,"f":2,"n":2,"theta":-2},"<=",".89982"),
        test("capacityB",{"d":5,"f":2,"n":2,"theta":-2},"<=","1.89982")]
    a["goals"]=[t for t in a["goals"] if t["name"] not in ["exceptional22","spectral-second","spectral-first","ordinary22","proportional","projection"]]
    # E1 = 2theta + 1.5d + (s+d+f+n-theta+d+f)/2 - 1
    a["goals"] += [
        test("proportional",{"diagonal":1},"<","-.00017"),
        test("ordinary",{"charge":1,"first":".5"},"<","-.000089"),
        test("P",{"dual":1,"level":"-375/512"},"<","-.000001"),
        test("phase",{"H":1},"<",".201"),
        test("argument-exact",{"y":1},"=",".5"),
        test("stationary",{"d":1,"H":-1,"K":-1},">",".0499"),
        test("match",{"charge":1,"first":".5","theta":"-1.5","s":"-.5","n":"-.5","d":"-2.5","f":-1},"=",-1)]
    yield 'ordinary',a
    v=[var("theta",".025"),var("beta",".57452"),var("xi",".57452"),var("d",".342")]
    domain=[test("range",{"theta":1,"xi":1},">=",".49999999995"),
            test("bridge",{"xi":1,"beta":-1},"<=","-.000001"),
            test("one",{"beta":2,"d":-1},"<=",".89982"),
            test("two",{"beta":2,"d":3},"<=","1.89982")]
    steps=dict(H={"xi":1,"beta":1,"theta":2,"1":-1},K={"beta":1,"xi":-1},
               E={"theta":2,"d":"1.5","beta":".5","xi":".5","1":-1},
               gain={"beta":2,"theta":2,"d":"-31/8"},
               old={"E":1,"gain":"7/64"},
               common={"old":1,"H":".5","d":"-.5"},
               alt={"old":1,"K":"7/32","theta":"7/32","H":"-7/32"})
    target="-.00008"
    yield "new",make(v,domain,steps,[test("unweighted",{"E":1},"<",target),
              test("shared-large",{"common":1},"<",target),
              test("shared-small",{"alt":1},"<",target)],"Improved spectral estimate and norm for common factors")
    old=[test("untreated",{"old":1},"<",target)]
    yield "control",make(v,domain,steps,old,"Original spectral factor without the new saving")
    hard=domain+[test("expensive",{"theta":"71/32","d":"551/512","beta":"23/32","xi":".5"},">=",".99992")]
    yield 'geometry',make(v,hard,steps,[
        test("first",{"d":1,"K":-2},">",".01"),
        test("second",{"d":1,"H":-1,"K":-1},">",".049"),
        test("third",{"d":1,"K":-1,"theta":-1},">",".08")],
        "Small determinant range hypotheses when the old bound does not suffice")

if __name__=="__main__":
    for name,obj in amended():
        if sys.argv[1:]==["print",name]:
            print(json.dumps(obj,sort_keys=True))
            break
        r=calculate(obj,max_steps=30000)
        s=json.dumps([obj,r],sort_keys=True,separators=(',',':'))
        print(name,r["status"],len(r["bounds"]),30000-r["remaining"],hashlib.sha256(s.encode()).hexdigest())
        for t in r['bounds']:
            if t["status"]!="checked": print(t["name"],t.get("counterexample",t.get("reason")))
