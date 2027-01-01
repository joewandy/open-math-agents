import G41Partner

/-! Apply signs only after proving the two pointwise inequalities.
The charge may be nonzero only at the one reserved prime. -/
noncomputable section
namespace Gap287.G41.Rosser
open Finset Real
open scoped Classical
set_option maxHeartbeats 1900000

def Ready (Z v : ℕ) (V : ℝ) (y : ℕ) :=
  y ≠ 0 ∧ ∀ p ∈ y.primeFactors, p ≠ v → Z < p ∧ lg p ≠ directEnd*V

def reserve (v y : ℕ) : ℝ := if v ∈ y.primeFactors then 1 else 0

variable {y Z v : ℕ} {V z : ℝ}

theorem reservePos (v y : ℕ) : 0 ≤ reserve v y := by unfold reserve;split <;> norm_num

theorem roughAbove (p : ℕ) : V*4 < 68*log (p:ℝ) ↔ directEnd*V < lg p := by
  unfold directEnd lg
  constructor <;> intro e <;> linarith only [e]

theorem roughUpper (vp : 0 < V) (ready : Ready Z v V y)
    (cut : z ≤ directEnd) (d : ℝ) :
    Test.rough V y ≤ upperPair Z v V z d (hit y) := by
  unfold Test.rough
  split
  next eq =>
    have avoid (p : ℕ) (pr : p.Prime) (lt : lg p < directEnd*V) : ¬p ∣ y :=
      fun dv => lt.not_ge ((roughAbove p).mp (eq p
        (Nat.mem_primeFactors.mpr ⟨pr,dv,ready.1⟩))).le
    apply clearUpper
    · intro p hp
      obtain ⟨pr,_,_,_,h⟩ := blockSpec.mp hp
      exact avoid p pr (h.trans_le (by unfold small directEnd;linarith only [vp]))
    intro p hp
    obtain ⟨pr,_,_,_,h⟩ := blockSpec.mp hp
    exact avoid p pr (h.trans_le (mul_le_mul_of_nonneg_right cut vp.le))
  exact upperPos .. 

theorem roughLower (ready : Ready Z v V y) (d : ℝ) :
    lowerPair Z v V directEnd d (hit y) ≤ Test.rough V y + reserve v y := by
  apply (pairBounds Z v V directEnd d (hitRange _ y) (hitRange _ y)).1.trans
  by_cases occurs : ∃ p ∈ y.primeFactors, p ≠ v ∧ lg p < directEnd*V
  · obtain ⟨p,hp,ne,lt⟩ := occurs
    have pp := Nat.prime_of_mem_primeFactors hp
    have large := (ready.2 p hp ne).1
    have dv := Nat.dvd_of_mem_primeFactors hp
    have z : survival (short Z v V) (hit y) * survival (long Z v V directEnd) (hit y) = 0 := by
      rcases lt_or_ge (lg p) (small V) with l|h
      · have mem : p ∈ short Z v V :=
          blockSpec.mpr ⟨pp,large,ne,(lgPositive pp).le,l⟩
        rw [whenHit mem dv,zero_mul]
      have mem : p ∈ long Z v V directEnd := blockSpec.mpr ⟨pp,large,ne,h,lt⟩
      rw [whenHit mem dv,mul_zero]
    rw [z]
    exact add_nonneg (Test.roughPos ..) (reservePos ..)
  have bound (P : Finset ℕ) : survival P (hit y) ≤ 1 :=
    prod_le_one (fun p h => sub_nonneg.mpr (hitRange P y _ h).2)
      (fun p h => sub_le_self _ (hitRange P y _ h).1)
  apply (mul_le_one₀ (bound _) (survivalNonneg (hitRange _ _)) (bound _)).trans
  by_cases exc : v ∈ y.primeFactors
  · rw [reserve,if_pos exc]
    exact le_add_of_nonneg_left (Test.roughPos ..)
  have full : ∀ p ∈ y.primeFactors, V*4 < 68*log (p:ℝ) := by
    intro p hp
    have ne : p ≠ v := fun e => exc (e ▸ hp)
    exact (roughAbove p).mpr (lt_of_le_of_ne (le_of_not_gt (fun l => occurs ⟨p,hp,ne,l⟩))
      (ready.2 p hp ne).2.symm)
  rw [Test.rough,if_pos full]
  exact le_add_of_nonneg_right (reservePos ..)

def charge (a : ℝ) (v y : ℕ) := max 0 (-a) * reserve v y

theorem signed (vp : 0 < V) (ready : Ready Z v V y) (d a : ℝ) (keep : Bool) :
    a * Test.rough V y ≤ directWeight Z v V d a keep (hit y) + charge a v y := by
  rw [directWeight,charge]
  split
  next pos =>
    apply le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (roughUpper vp ready (min_le_left ..) d) pos)
    exact mul_nonneg (le_max_left ..) (reservePos ..)
  next neg =>
    have h := le_of_not_ge neg
    rw [max_eq_right (neg_nonneg.mpr h)]
    split
    · linarith only [mul_le_mul_of_nonpos_left (roughLower ready d) h]
    exact (mul_nonpos_of_nonpos_of_nonneg h (Test.roughPos ..)).trans
      (add_nonneg le_rfl (mul_nonneg (neg_nonneg.mpr h) (reservePos ..)))

theorem reversed (Z v : ℕ) (vp : 0 < V) (large : V ≤ lg y) :
    (if y.Prime then (1:ℝ) else 0) ≤ reverseWeight Z v V (hit y) := by
  split
  next py =>
    have avoid (p : ℕ) (pp : p.Prime) (lt : lg p < V) : ¬p ∣ y := by
      intro d
      have e := (Nat.prime_dvd_prime_iff_eq pp py).mp d
      exact lt.not_ge (e.symm ▸ large)
    apply clearUpper
    · intro p hp
      obtain ⟨pp,_,_,_,h⟩ := blockSpec.mp hp
      exact avoid p pp (h.trans_le (by unfold small;linarith only [vp]))
    intro p hp
    obtain ⟨pp,_,_,_,h⟩ := blockSpec.mp hp
    exact avoid p pp (h.trans_le (by unfold reverseEnd;linarith only [vp]))
  exact upperPos ..

#print axioms reservePos
#print axioms roughAbove
#print axioms roughUpper
#print axioms roughLower
#print axioms signed
#print axioms reversed
end Gap287.G41.Rosser
