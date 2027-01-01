import G41TiltLocal

/-! Nonnegativity of the quadratic form with arbitrary real row weights.
We retain a common finite prime pool throughout the induction. -/
noncomputable section
namespace Gap287.G41.Tilt
open Finset Rounding
set_option maxHeartbeats 3500000

variable {k p : ℕ} {E H S : Finset ℕ}
variable (X : Finset (Fin k → ℕ))

def entry (E H : Finset ℕ) (m n : Fin k → ℕ) (p : ℕ) :=
  if p ∈ H then Local.factor p (owner m p) * Local.factor p (owner n p)
  else Local.joint E p (owner m p) (owner n p)

def quadratic (X : Finset (Fin k → ℕ)) (E H S : Finset ℕ) (c : (Fin k → ℕ) → ℝ) :=
  ∑ m ∈ X, ∑ n ∈ X, c m * c n * ∏ p ∈ S, entry E H m n p

private def blank (p : ℕ) (c : (Fin k → ℕ) → ℝ) (m : Fin k → ℕ) :=
  c m * Local.factor p (owner m p)

private def test (E : Finset ℕ) (p q : ℕ) (c : (Fin k → ℕ) → ℝ) (m : Fin k → ℕ) :=
  c m * atRoot E p q (owner m p)

private lemma force (E : Finset ℕ) (fresh : p ∉ S) (hit : p ∈ H)
    (c : (Fin k → ℕ) → ℝ) :
    quadratic X E H (insert p S) c = quadratic X E H S (blank p c) := by
  unfold quadratic blank
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  rw [prod_insert fresh,entry,if_pos hit]
  ring

private lemma commute (T : Finset ℕ) (f : ℕ → (Fin k → ℕ) → (Fin k → ℕ) → ℝ) :
    (∑ q ∈ T, ∑ m ∈ X, ∑ n ∈ X, f q m n) =
      ∑ m ∈ X, ∑ n ∈ X, ∑ q ∈ T, f q m n := by
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]

private lemma expand (sub : E ⊆ range k) (ec : E.card = 2) (kp : k < p)
    (fresh : p ∉ S) (miss : p ∉ H) (c : (Fin k → ℕ) → ℝ) :
    ((p:ℝ)-2)*quadratic X E H (insert p S) c =
      ((p:ℝ)-k)*quadratic X E H S (blank p c) +
        ∑ q ∈ range k \ E, quadratic X E H S (test E p q c) := by
  unfold quadratic blank test
  rw [mul_sum,mul_sum,commute,← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  rw [prod_insert fresh,entry,if_neg miss]
  let A := owner m p
  let B := owner n p
  let w := ∏ q ∈ S, entry E H m n q
  calc
    _ = c m * c n * w * (((p:ℝ)-2)*Local.joint E p A B) := by
      unfold w A B
      ring
    _ = _ := by
      rw [localSplit sub ec kp,mul_add,mul_sum]
      unfold A B w
      congr 1
      · ring
      apply sum_congr rfl
      intro q _
      ring

private lemma outside (E H : Finset ℕ) (fresh : p ∉ S) (c : (Fin k → ℕ) → ℝ) :
    quadratic X E (insert p H) S c = quadratic X E H S c := by
  unfold quadratic
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  apply congrArg (c m * c n * ·)
  apply prod_congr rfl
  intro q hq
  have ne : q ≠ p := fun e => fresh (e ▸ hq)
  simp only [entry,mem_insert,ne,false_or]

private lemma price (sub : E ⊆ range k) (ec : E.card = 2) (kp : k < p) :
    0 < (p:ℝ) - k ∧ 0 < (p:ℝ) - 2 ∧ 1 ≤ ((p:ℝ)-2)/((p:ℝ)-k) := by
  have s : (2:ℝ) ≤ k := by
    exact_mod_cast (show 2 ≤ k by simpa only [ec,card_range] using card_le_card sub)
  have l : (k:ℝ) < p := by exact_mod_cast kp
  exact ⟨sub_pos.mpr l,sub_pos.mpr (s.trans_lt l),
    (one_le_div (sub_pos.mpr l)).mpr (by linarith only [s])⟩

/-- After fixing a root or a blank, the remaining form still has the
same real coefficient in each of its two arguments. -/
theorem nonnegative (sub : E ⊆ range k) (ec : E.card = 2)
    (rough : ∀ p ∈ S, k < p) (H : Finset ℕ) (c : (Fin k → ℕ) → ℝ) :
    0 ≤ quadratic X E H S c := by
  induction S using Finset.induction_on generalizing c with
  | empty =>
    simp only [quadratic,prod_empty,mul_one,← mul_sum,← sum_mul]
    exact mul_self_nonneg _
  | @insert p S fresh ih =>
    have kp := rough p (mem_insert_self ..)
    have next : ∀ q ∈ S, k < q := fun q hq => rough q (mem_insert_of_mem hq)
    by_cases hit : p ∈ H
    · rw [force X E fresh hit]
      exact ih next _
    obtain ⟨d,u,_⟩ := price sub ec kp
    apply nonneg_of_mul_nonneg_right _ u
    rw [expand X sub ec kp fresh hit]
    exact add_nonneg (mul_nonneg d.le (ih next _)) (sum_nonneg fun _ _ => ih next _)

private lemma forceOne (sub : E ⊆ range k) (ec : E.card = 2) (rough : ∀ p ∈ S, k < p)
    (kp : k < p) (miss : p ∉ H) (c : (Fin k → ℕ) → ℝ) :
    quadratic X E (insert p H) S c ≤ ((p:ℝ)-2)/((p:ℝ)-k) * quadratic X E H S c := by
  obtain ⟨d,_,u⟩ := price sub ec kp
  by_cases member : p ∈ S
  · have fresh : p ∉ S.erase p := notMem_erase _ _
    have next : ∀ q ∈ S.erase p, k < q := fun q hq => rough q (mem_erase.mp hq).2
    rw [← insert_erase member,force X E fresh (mem_insert_self p H),outside X E H fresh,
      div_mul_eq_mul_div,le_div_iff₀ d,expand X sub ec kp fresh miss,mul_comm]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => nonnegative X sub ec next H _)
  rw [outside X E H member]
  exact le_mul_of_one_le_left (nonnegative X sub ec rough H c) u

/-- Charge the reciprocal blank probabilities only for forced primes.
Indices outside the actual pool change no local factor. -/
theorem compare (sub : E ⊆ range k) (ec : E.card = 2)
    (rough : ∀ p ∈ S, k < p) (large : ∀ p ∈ H, k < p) (c : (Fin k → ℕ) → ℝ) :
    quadratic X E H S c ≤ (∏ p ∈ H, ((p:ℝ)-2)/((p:ℝ)-k)) * quadratic X E ∅ S c := by
  induction H using Finset.induction_on with
  | empty => simp
  | @insert p H fresh ih =>
    have kp := large p (mem_insert_self ..)
    have next : ∀ q ∈ H, k < q := fun q hq => large q (mem_insert_of_mem hq)
    rw [prod_insert fresh,mul_assoc]
    exact (forceOne X sub ec rough kp fresh c).trans
      (mul_le_mul_of_nonneg_left (ih next) (zero_le_one.trans (price sub ec kp).2.2))

#print axioms nonnegative
#print axioms compare
end Gap287.G41.Tilt
