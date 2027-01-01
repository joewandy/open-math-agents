import Assemble

namespace Gap287.Signed
noncomputable section
open Erdos287 Erdos287.PairPrimeMoment Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def price (ε X U V D C T E : ℝ) (cost : ℝ → ℝ) : ℝ :=
  endTerms ε X U V D T E + 2 * ∑ j ∈ indices ε X V C D, cost (secondHWindowScale j)

def ordinary (U V D C T F E P : ℝ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ ((2 : ℝ) ^ (10 ^ 24 : ℕ)) * F *
    (U * V) ^ (5 * ((1 : ℝ) / 10 ^ 15)) * (1 + Real.log (2 * height U V C P T)) ^ 2 *
    (C * D * U ^ 2 * V ^ 2 + C ^ 2 * D * U * V * Real.sqrt V) * E)

def averaged (U V D C T F E P : ℝ) : ℝ :=
  Real.exp 4200000 * ((1 + Real.log (2 * height U V C P T)) * (1 + Real.log (2 * (U * V))) *
    min 1 ((2 * V * C / D / P) ^ 2) * D * U * Real.sqrt (V * P) *
    Real.sqrt ((1 + P / (U * V)) * (1 + T / (U * V))) * Real.sqrt E *
    (Real.sqrt F * max 1 (((C / (2 * Real.pi)) ^ 2 * V / (U * V) ^ (31 / 16 : ℝ)) ^ (7 / 64 : ℝ))))

def Divisors (U V F : ℝ) : Prop :=
  1 ≤ F ∧ ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
    ((l : ℕ).divisors.card : ℝ) ≤ F

def AllWindows (ε X U V D C T bound : ℝ) : Prop :=
  ∀ (P : ℝ), 1 ≤ P → P ≤ 30 * X ^ ε * max 1 (V * C / D) →
    100 * Real.exp 6 ≤ height U V C P T ∧ P ≤ bound

theorem complete_classical {ε X U V D C T F : ℝ} (R : Ranges ε X U V D C T)
    (div : Divisors U V F) (test : AllWindows ε X U V D C T (U * V))
    (tl : T ≤ U * V) (negW : Bool) (B : Table) :
    let E := energy T U V negW B
    ‖physical D C T U V negW B‖ ≤ price ε X U V D C T E (ordinary U V D C T F E) := by
  apply assemble R negW B (ordinary U V D C T F (energy T U V negW B))
  intro P hp hu negH
  exact Real.le_sqrt_of_sq_le (signed_estimate R.u R.v (zero_lt_one.trans_le R.d)
    (zero_lt_one.trans_le R.c) hp (zero_lt_one.trans_le R.t)
    (test P hp hu).1 rfl (test P hp hu).2 tl negH negW B div.1 div.2)

theorem complete_averaged (ks : KimSarnak) {ε X U V D C T F : ℝ} (R : Ranges ε X U V D C T)
    (div : Divisors U V F) (test : AllWindows ε X U V D C T ((U * V) ^ (375 / 512 : ℝ)))
    (negW : Bool) (B : Table) :
    let E := energy T U V negW B
    ‖physical D C T U V negW B‖ ≤ price ε X U V D C T E (averaged U V D C T F E) := by
  apply assemble R negW B (averaged U V D C T F (energy T U V negW B))
  intro P hp hu negH
  exact averaged_estimate ks R.u R.v (zero_lt_one.trans_le R.d)
    (zero_lt_one.trans_le R.c) hp (zero_lt_one.trans_le R.t)
    (test P hp hu).1 rfl (test P hp hu).2 negH negW B div.1 div.2

#print axioms complete_classical
#print axioms complete_averaged
end
end Gap287.Signed
