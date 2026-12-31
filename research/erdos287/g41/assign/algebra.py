"""Conditional exponent ledger. Every variable ranges continuously."""
from pathlib import Path
import sys,json,hashlib
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'g39'))
from ledger import var,test,make,calculate

def tests():
    # B = nu + r + epsilon - .025, X = xi + theta - .025.
    v=[var("B",".57452"),var("X",".57452",".47499999995"),var("d",".342"),var("g",".342")]
    dom=[test("slack",dict(B=1,X=-1),">=",".000001"),
         test("one",dict(B=2,d=-1),"<=",".89982"),
         test("two",dict(B=2,d=3),"<=","1.89982"),
         test("divisor",dict(g=1,d=-1),"<=",0)]
    steps=dict(H={"B":1,"X":1,"1":"-.95"},K={"B":1,"X":-1},
               E={"B":".5","X":".5","d":"1.5","1":"-.95"},
               base={"E":1,"g":"-.5"},lev={"d":2,"g":-1},
               oldgain={"B":2,"d":"-31/8","g":"31/16","1":".05"},
               standard={"base":1,"oldgain":"7/64"},
               boost={"standard":1,"K":"7/32","H":"-7/32","1":"7/1280"},
               reduced={"E":1,"g":-1},
               fixed={"B":2,"d":-2,"g":1,"1":".05"})
    def upper(name,**e):return test(name,e,"<","-.00008")
    yield "common",make(v,dom,steps,[
        test("minimum",dict(d=1),">",".05"),
        test("poisson",dict(H=1),"<",".20"),
        test("spacing",dict(d=1,H=-1),">",".05018"),
        test("dual",dict(d=1,H=-1,K=-1),">",".05017"),
        test("accumulation",dict(d=1,K=-1),">",".05017"),
        test("twice",dict(d=1,K=-2),">",".05"),
        test("diagonal",dict(B=2,d=-1),"<",".89983"),
        upper("ordinary",E=1),
        upper("baseTerm",base=1),
        upper("ramanujan",base=1,K=".5",H=".5",d="-.5")],"All dyadic blocks")
    small=[*dom,test("low",dict(g=1,d="-.6"),"<=",0)]
    yield "small",make(v,small,steps,[
        test("first",dict(d=1,lev="-375/512"),"<","-.001"),
        upper("new",boost=1)],"Small common divisor")
    large=[*dom,test("high",dict(g=1,d="-.6"),">=",0)]
    yield "large",make(v,large,steps,[upper("ordinaryFixed",reduced=1),
                 upper("largeFixed",reduced=1,fixed="7/64")],"Fixed bound using full savings from the reduced level")
if __name__=="__main__":
    for name,x in tests():
        result=calculate(x,max_steps=30000)
        data=json.dumps([x,result],sort_keys=True,separators=(',',':'))
        print(name,result['status'],len(result['bounds']),30000-result['remaining'],hashlib.sha256(data.encode()).hexdigest())
        for t in result['bounds']:
            if t['status']!='checked':print(t['name'],t.get('counterexample',t.get('reason')))
