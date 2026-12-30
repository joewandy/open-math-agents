import G27Majority
import G27Inverse
import Mathlib.FieldTheory.Finite.Basic

/-! Exact projection to one prime-power row whose final site is the maximum.
The number of allowed cofactors need only be smaller than the prime. -/

namespace Gap287.G27

open Finset

/-- All cofactors are units modulo p. Clearing with their product links
the denominator condition to the sum of the inverses in the prime field. -/
private theorem longRowZero {p e K : ℕ} {J : Finset ℕ}
    (hp : p.Prime) [Fact p.Prime] (he : 0 < e) (cut : K < p) (sub : J ⊆ Icc 1 K) :
    cancels {p^e} (J.image (fun j => j*p^e)) ↔ (∑ j ∈ J, (j : ZMod p)⁻¹) = 0 := by
  let D := ∏ j ∈ J, j
  let F := J.image (fun j => j*p^e)
  have hd : ∀ j ∈ J, j ∣ D := fun j hj => dvd_prod_of_mem id hj
  have hu : ∀ j ∈ J, (j : ZMod p) ≠ 0 := by
    intro j hj
    obtain ⟨lo, hi⟩ := mem_Icc.mp (sub hj)
    exact (ZMod.natCast_eq_zero_iff j p).not.mpr (Nat.not_dvd_of_pos_of_lt lo (hi.trans_lt cut))
  have hD : (D : ZMod p) ≠ 0 := by
    unfold D
    rw [Nat.cast_prod]
    exact prod_ne_zero_iff.mpr hu
  have free : ¬p ∣ D := (ZMod.natCast_eq_zero_iff D p).not.mp hD
  have pos : 0 < D := prod_pos fun j hj => (mem_Icc.mp (sub hj)).1
  have scale : (∑ j ∈ J, (j : ZMod p)⁻¹) * D = ↑(∑ j ∈ J, D / j) := by
    rw [sum_mul, Nat.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    have eq : (D : ZMod p) = (j : ZMod p) * ↑(D / j) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (hd j hj)]
    rw [eq, inv_mul_cancel_left₀ (hu j hj)]
  have hq := pow_pos hp.pos e
  have inj : Function.Injective (fun j : ℕ => j*p^e) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_right hq h
  have clears : ∀ n ∈ F, p^e ∣ n → n / p^e ∣ D := by
    intro n hn _
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    rw [Nat.mul_div_cancel _ hq]
    exact hd j hj
  have hall : F.filter (fun n => p^e ∣ n) = F := by
    refine filter_eq_self.mpr fun n hn => ?_
    obtain ⟨j, _, rfl⟩ := mem_image.mp hn
    exact dvd_mul_left _ _
  have hlocal := topLocal hp he pos free clears
  rw [hall] at hlocal
  unfold F at hlocal
  rw [sum_image (f := fun n => D / (n / p^e)) inj.injOn] at hlocal
  simp only [Nat.mul_div_cancel _ hq] at hlocal
  simp only [cancels, mem_singleton, forall_eq, rs]
  rw [hlocal, ← ZMod.natCast_eq_zero_iff, ← scale, mul_eq_zero, or_iff_left hD]

/-- Every legal pattern on this row ending at the maximum is realized
by some exact sum with endpoints 2 and K*p^e, and conversely. -/
theorem longMask {p e K : ℕ} {J : Finset ℕ} (hp : p.Prime) [Fact p.Prime]
    (he : 0 < e) (cut : K < p) (big : 2^17000 ≤ K*p^e) (sub : J ⊆ Icc 1 K)
    (last : K ∈ J) :
    (∃ S, fixedUnit (K*p^e) S ∧ ∀ j : ℕ, (j*p^e ∈ S ↔ j ∈ J)) ↔
      (∑ j ∈ J, (j : ZMod p)⁻¹) = 0 := by
  let M := K*p^e
  let F := J.image (fun j => j*p^e)
  have hq := pow_pos hp.pos e
  have tall : M.sqrt < p^e := Nat.sqrt_lt.mpr
    (Nat.mul_lt_mul_of_pos_right (cut.trans_le (Nat.le_self_pow he.ne' _)) hq)
  have rows : largeRows M.sqrt {p^e} := by
    intro q h
    rw [mem_singleton.mp h]
    exact ⟨tall, p, e, hp, he, rfl⟩
  have sites : patternOn M {p^e} F := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    obtain ⟨lo, hi⟩ := mem_Icc.mp (sub hj)
    have hlow : 2 ≤ p^e := Nat.one_lt_pow he.ne' hp.one_lt
    exact ⟨hlow.trans (Nat.le_mul_of_pos_left _ lo), Nat.mul_le_mul_right _ hi,
      p^e, mem_singleton_self _, dvd_mul_left _ _⟩
  have room : rs F + 4 * (Nat.primeCounting M.sqrt : ℚ) / M.sqrt ≤ 1/2 := by
    refine (augmentedSize big (Nat.sqrt_le' M) (Nat.lt_succ_sqrt' M) tall ?_).le
    intro n hn
    obtain ⟨a, b, q, hq', hd⟩ := sites n hn
    rw [mem_singleton.mp hq'] at hd
    exact ⟨a, b, .inl hd⟩
  have hb : 6 ≤ M.sqrt := le_trans (by decide) (shortRoot big)
  have project := projectWithRoom hb (Nat.sqrt_le' M) (Nat.lt_succ_sqrt' M) rows sites room
  have mem (j : ℕ) : j*p^e ∈ F ↔ j ∈ J := by
    constructor
    · intro hj
      obtain ⟨i, hi, hij⟩ := mem_image.mp hj
      exact Nat.eq_of_mul_eq_mul_right hq hij ▸ hi
    · exact fun hj => mem_image.mpr ⟨j, hj, rfl⟩
  refine Iff.trans ?_ (project.trans (longRowZero hp he cut sub))
  constructor
  · rintro ⟨S, ⟨two, _, bounds, total⟩, agree⟩
    refine ⟨S, two, bounds, total, ?_⟩
    rintro n ⟨q, h, hd⟩
    rw [mem_singleton.mp h] at hd
    obtain ⟨j, rfl⟩ := hd
    rw [Nat.mul_comm (p^e) j]
    exact (agree j).trans (mem j).symm
  · rintro ⟨S, two, bounds, total, preserve⟩
    have agree (j : ℕ) : j*p^e ∈ S ↔ j ∈ J :=
      (preserve _ ⟨p^e, mem_singleton_self _, dvd_mul_left _ _⟩).trans (mem j)
    exact ⟨S, ⟨two, (agree K).mpr last, bounds, total⟩, agree⟩

#print axioms longMask

end Gap287.G27
