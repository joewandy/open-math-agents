import G41PowerWindow

/-! The statement in the exact order of the receipt, with just the
lower endpoint changed. No input concerning large moduli is used. -/
namespace Gap287.G41.Power
open LocalGap287 Receipt Strip29.Display
open OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 50000
set_option maxRecDepth 50000

def residue (T : ℕ) : Prop :=
  ∀ A B : ℕ, 2 ≤ A → A ≤ B → Z < B → B < T → Mass A B → ¬ Candidate A B

theorem residue_iff (T : ℕ) : residue T ↔ Strip29.Strip Z T := by
  constructor
  · intro h M lo hi A S c
    exact h A M c.left c.range lo hi c.mass ⟨S,c.sub,c.hit,c.keep,c.test⟩
  rintro h A M a b lo hi m ⟨S,s,t,v,r⟩
  exact h M lo hi A S ⟨a,b,m,s,t,v,r⟩

theorem digits : 10^6633 ≤ Z ∧ Z < 10^6634 := by decide +kernel

theorem comparison : bottom < U ∧ U < Z ∧ Z < cut ∧ cut < lastBound H ∧
    lastBound H < originalTop :=
  ⟨lowerOrder.1, lowerOrder.2.1, lowerOrder.2.2, dayAboveCut, dayBelowTop⟩

theorem change (w : Window bottom Z) : H2 ↔ residue originalTop :=
  (receipt w).trans (residue_iff _).symm

#print axioms residue_iff
#print axioms digits
#print axioms comparison
#print axioms change
end Gap287.G41.Power
