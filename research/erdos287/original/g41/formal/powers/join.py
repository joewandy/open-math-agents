"""Emit the composition after all of the corresponding windows are checked."""
from pathlib import Path


def join(ids, depth=0):
    if len(ids) == 1:
        return "block" + str(ids[0])
    m = len(ids)//2
    sep = "\n" + " "*(4 + 2*depth)
    return ("(Window.join" + sep + join(ids[:m], depth+1) + sep +
            join(ids[m:], depth+1) + ")")


ids = list(range(13664, 17513, 4))
assert len(ids) == 963
imports = "import G41PowerFinish\n" + "".join("import WindowQ"+str(i)+"\n" for i in ids)
Path("G41PowerJoin.lean").write_text(imports + """
/-! Merge adjacent intervals with identical expressions at each join.
A window is open at its left endpoint and closed at its right endpoint. -/
namespace Gap287.G41.Power
open LocalGap287 Receipt Strip29.Display
open OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 50000

theorem complete : Window bottom Z :=
  """ + join(ids) + """

theorem noCandidate {B : ℕ} (lo : bottom < B) (hi : B ≤ Z) : Strip29.Clear B :=
  segment complete lo hi

theorem narrowed : H2 ↔ residue originalTop := change complete

theorem afterDay (h : H2 ↔ Strip29.Strip U (lastBound H)) :
    H2 ↔ residue (lastBound H) :=
  (day complete h).trans (residue_iff _).symm

theorem afterUpper (h : H2 ↔ Below cut) : H2 ↔ residue cut :=
  (combine complete h).trans (residue_iff _).symm

#print axioms complete
#print axioms noCandidate
#print axioms narrowed
#print axioms afterDay
#print axioms afterUpper
end Gap287.G41.Power
""")
