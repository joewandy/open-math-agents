"""Apply the frozen conditional-algebra checker to complete length domains.
The analytic meaning of a length and of each norm must be proved separately.
"""
from pathlib import Path
from hashlib import sha256
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from estimate.model import calculate


def var(name, upper, lower=0):
    return dict(name=name, quantifier="forall", lower=lower, upper=upper)


def test(name, left, op, right):
    return dict(name=name,left=left,op=op,right=right)


def make(variables,domain,steps,goals,expression):
    return dict(version=1, unit="log_x", variables=variables, domain=domain,
                steps=[dict(name=k,kind="affine",value=v) for k,v in steps.items()],
                goals=goals,expression=expression)


def spectral(steps, goals, precision, dual_slack="-.002"):
    # Physical length substitutions. Use the SAME variable in both fourth-power factors.
    steps.update(level={"U":1,"V":1}, dual={"V":1,"C":1,"D":-1},
                 y={"V":1,"C":1,"U":"1/2","dual":"-1/2","T":"-1/2"},
                 first={"C":1,"D":1,"U":2,"V":2},
                 second={"C":2,"D":1,"U":1,"V":"3/2"},
                 zero={"D":2,"T":1,"U":1})
    goals.extend([test("dualPositive",{"dual":1},">",".01"),
                  test("dualFits",{"dual":1,"level":-1},"<",dual_slack),
                  test("determinantFits",{"T":1,"level":-1},"<","-.01"),
                  test("argument",{"y":1},">",".10"),
                  test("upperArgument",{"V":1,"C":1,"U":".5"},"<",2),
                  test("upperLevel",{"level":1},"<",2)])
    for name in ("first","second","zero"):
        goals.append(test("spectral-"+name,{"charge":2,name:1},"<",precision))


def type_one(marked, old=False, dual_slack="-.002"):
    vv=[var("theta",".019"),var("r",".185"),var("s",".406"),var("m",".611",".465")]
    rho={"r":1,"s":1}
    dim={"r":1,"s":1,"theta":1}
    h={**dim,"m":-1}
    domain=[test("realSize",rho,"<=",".591" if marked else ".553006"),
            test("large",dim,">=",".49999999995"),
            test("frequency",h,">=","-.000001")]
    steps=dict(N={"1":1,"m":-1},H=h,
               # One outside sum over q and j = h/r modulo Fq. Original two classes cost Q^2.
               outer={"theta":3 if old else 2,"s":1,"N":1},
               poisson={"m":1,"theta":-1,"r":-1,"s":-1},
               factor={"outer":1,"poisson":2,"1":-2},
               diagonal={"factor":1,"theta":1,"r":1,"H":1,"s":1,"N":1},
               # Nonzero determinant. Use only Q | det in either count.
               norm={"r":1,"H":1},charge={"factor":1,"norm":1},
               U={"theta":1},V={"r":2},T={"H":1,"r":1},C={"s":1},D={"N":1})
    goals=[test("height",{"H":1,"r":-1},"<","-.03"),
           test("proportional",{"diagonal":1},"<","-.0001"),
           test("norm-payment",{"charge":1,"theta":-2 if old else -1},"=",-1)]
    spectral(steps,goals,"-.0001",dual_slack)
    return make(vv,domain,steps,goals,"Smooth factor. Two frozen classes" if old else
                "Smooth factor. Freeze one quotient, all coprime classes including zero frequency residues.")


def type_two(kind):
    # Conservative envelope. No packing assumption is made by the checker.
    marked = kind=="G35"
    full = kind=="G38"
    dc = ".342" if marked else ".245779" if full else ".270001"
    vv=[var("theta",".019"),var("n","1/3",".05" if marked else ".065"),
        var("s","1/3"),var("d",dc),var("f",".38")]
    dim={"s":1,"d":1,"f":1,"theta":1}
    h={"d":2,"f":2,"s":1,"theta":1,"n":1,"1":-1}
    domain=[test("large",dim,">=",".49999999995"),
            test("shared",{"s":1,"theta":1,"n":-1},"<=","-.000001"),
            test("frequency",h,">=","-.000001")]
    if marked:
        domain += [test("beta",{"d":1,"f":1,"n":1,"theta":-1},"<=",".59031"),
                   test("capacityA",{"d":1,"f":2,"n":2,"theta":-2},"<=",".92362"),
                   test("capacityB",{"d":5,"f":2,"n":2,"theta":-2},"<=","1.92362"),
                   test("capacityE",{"d":1175,"f":624,"n":624,"theta":-624},"<=","490.31936")]
    else:
        domain += [test("both",{"d":1,"f":1,"n":1,"theta":-1},"<=",".553007" if full else ".540007"),
                   test("last",{"f":1,"n":1,"theta":-1},"<=",".368674" if full else ".380007")]
    steps = dict(M={"1":1,"n":-1},R={"d":1,"f":1},S={"s":1,"theta":1},
                 K={"n":1,"S":-1},H=h,base={"M":1,"n":2,"S":-1},
                 outer={"theta":1,"n":2,"f":1,"R":1},
                 poisson={"M":1,"R":-2,"S":-1},
                 factor={"outer":1,"base":-2,"poisson":2},
                 diagonal={"factor":1,"theta":1,"K":1,"n":2,"R":1,"f":1,"d":1,"H":1},
                 norm={"K":"1/2","d":1,"H":1},charge={"factor":1,"norm":1},
                 U={"d":2},V=0,T={"K":1,"d":1,"H":1},C={"n":1,"R":1},D={"n":1,"f":1})
    goals=[test("height",{"H":1,"d":-1},"<","-.037"),
           test("leading",{"d":1},">",".037"),
           test("mixed-rounding",{"R":1,"S":1,"M":-1},"<","-.05"),
           test("proportional",{"diagonal":1},"<","-.0003"),
           test("projection",{"factor":1,"theta":-1,"d":1,"R":2,"n":2},"=",0)]
    spectral(steps,goals,"-.00019")
    if marked:
        goals.extend([test("ordinary22",{"charge":1,"first":"1/2"},"<","-.00018"),
                      test("exceptional22",{"charge":1,"first":"1/2","C":"7/32","d":"-217/512"},"<","-.00018")])
    return make(vv,domain,steps,goals,"Short subproduct with both columns using the full auxiliary modulus. "+kind)


def check(name, data):
    result=calculate(data,max_steps=30000)
    encoded=json.dumps([data,result],separators=(",",":"),sort_keys=True).encode()
    print(name, result["status"],len(result["bounds"]),"tests",30000-result["remaining"],"spent",
          result["blockers"],sha256(encoded).hexdigest())
    for a in result["bounds"]:
        if a["status"]!="checked":
            print("  ",a["name"],a.get("counterexample",a.get("reason")))
    if len(sys.argv)>1 and sys.argv[1]==name:
        print(json.dumps([data,result],sort_keys=True,indent=2))
    return result


if __name__=="__main__":
    for m in (False,True):
        for o in (False,True):
            check(("G35" if m else "G38")+("-two" if o else "-one"),type_one(m,o))
    for x in ["G38","G39","G35"]:
        check(x+"-shared",type_two(x))
