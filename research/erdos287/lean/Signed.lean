import Exclusion
import Mathlib

/-! A parametric way of obtaining valid joint restrictions for the linear system.
The optional sites are an upper bound. No enumeration of their subsets is used. -/

namespace Gap287.G23a.Linear
open Finset
variable {S B U : Finset ℕ} {p e D : ℕ}

theorem between (q : ℤ) (hq : 0 < q) (v k : ℤ) (dvd : q ∣ v)
    (lo : q*k < v) (hi : v < q*(k+1)) : False := by
  obtain ⟨j,rfl⟩ := dvd
  have a := (mul_lt_mul_iff_right₀ hq).mp lo
  have b := (mul_lt_mul_iff_right₀ hq).mp hi
  omega

/-- To forbid selecting all of B, place every possible signed sum strictly
between two consecutive multiples of p. The sum has to be a multiple of p.
The multiplier and the signed lifts are free choices. -/
theorem signed_cut (one : mass S = 1) (pos : ∀ i ∈ S, 0 < i)
    (hp : p.Prime) (he : 0 < e) (mandatory : ∀ i ∈ B, p^e ∣ i)
    (allowed : ∀ i ∈ S, p^e ∣ i → i ∈ B ∪ U)
    (common : ∀ i ∈ B ∪ U, i / p^e ∣ D)
    (w : ℕ → ℤ) (t k : ℤ)
    (lifted : ∀ i ∈ B ∪ U, (p:ℤ) ∣ w i - t * ↑(D / (i / p^e)))
    (lo : (p:ℤ)*k < (∑ i ∈ B, w i) + ∑ i ∈ U, min (w i) 0)
    (hi : (∑ i ∈ B, w i) + (∑ i ∈ U, max (w i) 0) < (p:ℤ)*(k+1)) :
    ¬B ⊆ S := by
  intro all
  let R := S.filter (fun i => p^e ∣ i)
  have sub : R ⊆ B ∪ U := fun i hi =>
    allowed i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have core : B ⊆ R := fun i hi => mem_filter.mpr ⟨all hi,mandatory i hi⟩
  have rest : R \ B ⊆ U := by
    intro i h
    obtain ⟨mem,nmem⟩ := mem_sdiff.mp h
    exact (mem_union.mp (sub mem)).resolve_left nmem
  have dv : p ∣ ∑ i ∈ R, D / (i / p^e) :=
    row_dvd one pos hp he (fun i h a => common i (allowed i h a))
  have dv' : (p:ℤ) ∣ ∑ i ∈ R, (↑(D / (i / p^e)) : ℤ) := by
    exact_mod_cast dv
  have diff : (p:ℤ) ∣ ∑ i ∈ R, (w i - t * ↑(D / (i / p^e))) :=
    Finset.dvd_sum fun i h => lifted i (sub h)
  rw [sum_sub_distrib,← mul_sum] at diff
  have div : (p:ℤ) ∣ ∑ i ∈ R, w i := by
    simpa using dvd_add diff (dvd_mul_of_dvd_right dv' t)
  rw [← sum_sdiff core,add_comm] at div
  apply between p (by exact_mod_cast hp.pos) _ k div
  · have up : (∑ i ∈ R \ B, -min (w i) 0) ≤ ∑ i ∈ U, -min (w i) 0 :=
      sum_le_sum_of_subset_of_nonneg rest (fun i _ _ => neg_nonneg.mpr (min_le_right _ _))
    rw [sum_neg_distrib,sum_neg_distrib,neg_le_neg_iff] at up
    exact lo.trans_le (add_le_add_right
      (up.trans (sum_le_sum fun i _ => min_le_left _ _)) _)
  · have up : (∑ i ∈ R \ B, max (w i) 0) ≤ ∑ i ∈ U, max (w i) 0 :=
      sum_le_sum_of_subset_of_nonneg rest (fun i _ _ => le_max_right _ _)
    exact lt_of_le_of_lt (add_le_add_right
      ((sum_le_sum fun i _ => le_max_left (w i) 0).trans up) _) hi

/-- For every q = 7^e, the multiples 2q and 3q cannot both be chosen if all
denominators lie below 5q. The signed row is (-2,-1,4,3) in increasing order. -/
theorem seven (he : 0 < e) (one : mass S = 1) (pos : ∀ i ∈ S, 0 < i)
    (cap : ∀ i ∈ S, i < 5 * 7^e) (a : 2 * 7^e ∈ S) (b : 3 * 7^e ∈ S) : False := by
  let q := 7^e
  have qp : 0 < q := pow_pos (by decide) _
  let w (i : ℕ) : ℤ := if i = q then -2 else if i = 2*q then -1 else
    if i = 3*q then 4 else 3
  have w1 : w q = -2 := by simp [w]
  have w2 : w (2*q) = -1 := by simp [w,show 2*q ≠ q by omega]
  have w3 : w (3*q) = 4 := by
    simp [w,show 3*q ≠ q by omega,show 3*q ≠ 2*q by omega]
  have w4 : w (4*q) = 3 := by
    simp [w,show 4*q ≠ q by omega,show 4*q ≠ 2*q by omega,show 4*q ≠ 3*q by omega]
  apply signed_cut (B:={2*q,3*q}) (U:={q,4*q}) (p:=7) (D:=12) one pos
    (by norm_num) he _ _ _ w 1 0 _ _ _
  · intro i h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact a
    · exact b
  · intro i h
    change q ∣ i
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> exact dvd_mul_left _ _
  · intro i h dv
    obtain ⟨j,rfl⟩ := dv
    have upper : q*j < 5*q := cap _ h
    rw [mul_comm 5] at upper
    have jsmall := (mul_lt_mul_iff_right₀ qp).mp upper
    have jpos := Nat.pos_of_mul_pos_left (pos _ h)
    change q*j ∈ _
    interval_cases j <;> simp [mul_comm q]
  · intro i h
    change i / q ∣ 12
    simp only [mem_union,mem_insert,mem_singleton] at h
    rcases h with (rfl|rfl)|(rfl|rfl) <;>
      simp only [Nat.mul_div_cancel _ qp,Nat.div_self qp] <;> decide
  · intro i h
    change (7:ℤ) ∣ w i - 1 * ↑(12 / (i / q))
    simp only [mem_union,mem_insert,mem_singleton] at h
    rcases h with (rfl|rfl)|(rfl|rfl) <;>
      simp only [w1,w2,w3,w4,Nat.mul_div_cancel _ qp,Nat.div_self qp] <;> decide
  · norm_num [w1,w2,w3,w4,show 2*q ≠ 3*q by omega,show q ≠ 4*q by omega]
  · norm_num [w1,w2,w3,w4,show 2*q ≠ 3*q by omega,show q ≠ 4*q by omega]

#print axioms between
#print axioms signed_cut
#print axioms seven
end Gap287.G23a.Linear
