"""G35 widened affine estimates. This is algebra only."""
from pathlib import Path
from hashlib import sha256
import sys
import json
sys.path.insert(0,str(Path(__file__).parents[1]))
from ledger import type_one, type_two, calculate, test


def problems():
    first = type_one(True)
    next(v for v in first["variables"] if v["name"]=="r")["upper"]=".185001"
    yield "marked-smooth",first
    shared = type_two("G35")
    next(v for v in shared["variables"] if v["name"]=="f")["upper"]="1"
    shared["goals"]=[t for t in shared["goals"] if t["name"]!="spectral-second"]
    shared["goals"] += [
        test("phase",{"H":1},"<",".22"),
        test("average",{"dual":1,"level":"-375/512"},"<","-.000001"),
        test("third",{"charge":1,"zero":".5"},"<","-.00018"),
        test("fullY",{"y":1},"=",".5"),
    ]
    yield "marked-average",shared


if __name__=="__main__":
    for k,data in problems():
        r=calculate(data,max_steps=30000)
        body=json.dumps([data,r],sort_keys=True,separators=(",",":"))
        print(k,len(r["bounds"]),r["status"],r["blockers"],sha256(body.encode()).hexdigest())
        for t in r["bounds"]:
            if t["status"]!="checked":
                print(t)
        assert r["status"]=="checked"
        if k in sys.argv:
            print(body)
