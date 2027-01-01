import G41H2Mean
import G41Day

/-! Use the paid complete-modulus ranges on each sample. The second
statement uses the exact type of the revised interval equivalence. -/
noncomputable section
namespace Gap287.G41.Receipt
open Strip29.Display OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1
set_option maxHeartbeats 3000000

theorem cleared {M B : ℕ} (pair : Block M) (l : M ≤ B) (u : 64*B ≤ 65*M) :
    Strip29.Clear B := by
  intro A S c
  exact blockExcludes pair l u c.left c.mass ⟨S,c.sub,c.hit,c.keep,c.test⟩

def Test (T : ℕ) := ∀ M, Grid M → cut ≤ M → M < T → Short.Remaining M

theorem narrow {T : ℕ} (lt : cut < T) (u : ℕ)
    (above : ∀ B, cut ≤ B → B < T → Strip29.Clear B) :
    Strip29.Strip u T ↔ Strip29.Strip u cut := by
  constructor
  · exact fun h M lo hi => h M lo (hi.trans lt)
  intro h M lo hi
  rcases lt_or_ge M cut with small | big
  · exact h _ lo small
  exact above _ big hi

variable (bv : BV.Input) (me : Mertens.Input)
include bv me

theorem strictGrid {T : ℕ} (h : Test T) (B : ℕ) (big : cut ≤ B) (hi : B < T) :
    Strip29.Clear B := by
  obtain ⟨M,g,l,u,c⟩ := grid big
  exact cleared (pair l bv me (Short.combine l bv (h M g l (u.trans_lt hi)))) u c

theorem strictMean {T : ℕ} (first : Short.Remaining cut) (avg : Averaged T)
    (B : ℕ) (big : cut ≤ B) (hi : B < T) : Strip29.Clear B := by
  rcases le_or_gt (64*B) (65*cut) with small | large
  · exact cleared (pair le_rfl bv me (Short.combine le_rfl bv first)) big small
  obtain ⟨m,l,u,c,h⟩ := fromMean avg hi large.le
  exact cleared (pair l bv me (Short.combine l bv h)) u c

theorem failInterval {B : ℕ} (bad : ¬ Strip29.Clear B)
    (M : ℕ) (l : cut ≤ M) (u : M ≤ B) (c : 64*B ≤ 65*M) :
    ¬ Arithmetic.Target M ∧ ¬ Short.Remaining M := by
  have d : ¬ Arithmetic.Target M := fun h => bad (cleared (pair l bv me h) u c)
  exact ⟨d,fun h => d (Short.combine l bv h)⟩

theorem receipt (gridH : Test originalTop) : H2 ↔ Below cut :=
  reduce fun _ g l u => pair l bv me (Short.combine l bv (gridH _ g l u))

theorem at8200 (h : Short.Remaining (Family.maximum 8200)) :
    Strip29.Clear (Family.maximum 8200) := by
  have big := (Family.current 8200).mpr (by decide)
  exact cleared (pair big bv me (Short.combine big bv h)) le_rfl
    (Nat.mul_le_mul_right _ (by decide))

theorem dayGrid (sloan : H2 ↔ Strip29.Strip U (lastBound H))
    (g : Test (lastBound H)) : H2 ↔ Strip29.Strip U cut :=
  sloan.trans (narrow dayAboveCut U (strictGrid bv me g))

theorem dayMean (sloan : H2 ↔ Strip29.Strip U (lastBound H))
    (first : Short.Remaining cut) (avg : Averaged (lastBound H)) :
    H2 ↔ Strip29.Strip U cut :=
  sloan.trans (narrow dayAboveCut U (strictMean bv me first avg))

#print axioms cleared
#print axioms narrow
#print axioms strictGrid
#print axioms strictMean
#print axioms failInterval
#print axioms receipt
#print axioms at8200
#print axioms dayGrid
#print axioms dayMean
end Gap287.G41.Receipt
