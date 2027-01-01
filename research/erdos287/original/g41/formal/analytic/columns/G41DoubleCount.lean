import Erdos287.DivisorTuples
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.ModEq

/-! Physical-variable counts for the first square. The second short
residue may be a nontrivial unit multiple of the first one. -/
noncomputable section
namespace Gap287.G41.Double
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

def mark (P : Prop) : ℝ := if P then 1 else 0

theorem mark0 (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> norm_num

theorem mark1 (P : Prop) : mark P ≤ 1 := by unfold mark; split <;> norm_num

theorem markImp {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  by_cases a : P
  · rw [mark,mark,ite_eq_left a,ite_eq_left (h a)]
  rw [mark,ite_eq_right a]
  exact mark0 _

theorem markAnd (P Q : Prop) : mark (P ∧ Q) = mark P * mark Q := by
  by_cases p : P <;> simp [mark,p]

theorem markOr {P Q R : Prop} (h : P → Q ∨ R) : mark P ≤ mark Q + mark R := by
  by_cases p : P
  · rcases h p with q|r
    · exact (markImp (fun _ => q)).trans (le_add_of_nonneg_right (mark0 _))
    exact (markImp (fun _ => r)).trans (le_add_of_nonneg_left (mark0 _))
  rw [mark,ite_eq_right p]
  exact add_nonneg (mark0 _) (mark0 _)

theorem markUnion {I : Type*} {P : Prop} (T : Finset I) (Q : I → Prop)
    (h : P → ∃ i ∈ T, Q i) : mark P ≤ ∑ i ∈ T, mark (Q i) := by
  by_cases p : P
  · obtain ⟨i,hi,q⟩ := h p
    exact (markImp (fun _ => q)).trans (single_le_sum (f:=fun i => mark (Q i))
      (fun _ _ => mark0 _) hi)
  rw [mark,ite_eq_right p]
  exact sum_nonneg fun _ _ => mark0 _

theorem marks {I : Type*} (T : Finset I) (Q : I → Prop) [DecidablePred Q] :
    (∑ i ∈ T, mark (Q i)) = ((T.filter Q).card:ℝ) := by
  rw [← sum_boole]
  apply sum_congr rfl
  intro i _
  unfold mark
  split_ifs <;> rfl

theorem marksConst {I : Type*} (T : Finset I) {Q : I → Prop} (A : ℝ)
    {f : I → ℝ} (h : ∀ i ∈ T, f i ≤ mark (Q i)*A) :
    (∑ i ∈ T, f i) ≤ ((T.filter Q).card:ℝ)*A := by
  rw [← marks,sum_mul]
  exact sum_le_sum h

theorem progress {A B q : ℕ} {Q : ℕ → Prop}
    (h : ∀ i j, Q i → Q j → i ≡ j [MOD q]) :
    (∑ i ∈ Icc A B, mark (Q i)) ≤ (B:ℝ)/q+1 := by
  rw [marks]
  have t : ((Icc A B).filter Q).card ≤ B/q+1 := by
    apply (card_le_card_of_injOn (fun n : ℕ => n/q) (t:=range (B/q+1)) _ _).trans_eq
      (card_range _)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hi).1).2))
    intro i hi j hj e
    change i/q = j/q at e
    have a := Nat.mod_add_div i q
    have d : i%q = j%q := h i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
    rw [e,d,Nat.mod_add_div] at a
    exact a.symm
  exact (show (((Icc A B).filter Q).card:ℝ) ≤ ((B/q:ℕ):ℝ)+1 by exact_mod_cast t).trans
    (add_le_add Nat.cast_div_le le_rfl)

theorem multiples (B q : ℕ) (p : 0 < q) :
    (∑ i ∈ Icc 1 B, mark (q ∣ i)) ≤ (B:ℝ)/q := by
  rw [marks]
  have t : ((Icc 1 B).filter fun i => q ∣ i).card ≤ B/q := by
    apply (card_le_card_of_injOn (fun n : ℕ => n/q) (t:=Icc 1 (B/q)) _ _).trans_eq
    · simp
    · intro i hi
      obtain ⟨u,d⟩ := mem_filter.mp hi
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp u).1 d) p,
        Nat.div_le_div_right (mem_Icc.mp u).2⟩
    intro i hi j hj e
    change i/q = j/q at e
    exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
      ((congrArg (q * ·) e).trans (Nat.mul_div_cancel' (mem_filter.mp hj).2))
  exact (Nat.cast_le.mpr t).trans Nat.cast_div_le

theorem harmonic (R : ℕ) :
    (∑ j ∈ Icc 1 R, (j:ℝ)⁻¹) ≤ 1+Real.log R := by
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
    harmonic_le_one_add_log R

theorem harmonicPart (D R : ℕ) :
    (∑ j ∈ Ioc D R, (j:ℝ)⁻¹) ≤ 1+Real.log R := by
  exact (sum_le_sum_of_subset_of_nonneg
    (show Ioc D R ⊆ Icc 1 R from fun _ h => mem_Icc.mpr
      ⟨Nat.zero_lt_of_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩)
    (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))).trans (harmonic R)

theorem reciprocal (D R : ℕ) (dp : 0 < D) :
    (∑ j ∈ Ioc D R, ((j:ℝ)^2)⁻¹) ≤ (D:ℝ)⁻¹ := by
  by_cases h : D ≤ R
  · exact (sum_Ioc_inv_sq_le_sub dp.ne' h).trans (sub_le_self _ (by positivity))
  rw [Ioc_eq_empty_of_le (not_le.mp h).le,sum_empty]
  positivity

theorem tailPrice (D R : ℕ) (dp : 0 < D) {A B : ℝ} (ap : 0 ≤ A) (bp : 0 ≤ B) :
    (∑ j ∈ Ioc D R, (A * ((j:ℝ)^2)⁻¹ + B * (j:ℝ)⁻¹)) ≤
      A / D + B * (1+Real.log R) := by
  rw [sum_add_distrib,← mul_sum,← mul_sum,div_eq_mul_inv]
  exact add_le_add (mul_le_mul_of_nonneg_left (reciprocal D R dp) ap)
    (mul_le_mul_of_nonneg_left (harmonicPart D R) bp)

#print axioms progress
#print axioms multiples
#print axioms tailPrice
end Gap287.G41.Double
