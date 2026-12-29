import Core

/-! Remove the common denominator from the prime conditions in two different ways.
Either a single rational sum is on a specified grid, or inverse sums vanish in
the prime fields. No hypotheses on the number of prime factors of the sites. -/

namespace Gap287.G22

open Finset
open scoped Classical

def primorial (B : ℕ) : ℕ := ∏ p ∈ bases B, p
def multiplier (B : ℕ) : ℕ := clear B / primorial B
def mass (S : Finset ℕ) : ℚ := ∑ n ∈ S, (1:ℚ) / n

variable {A B p n D : ℕ} {S : Finset ℕ}

theorem primorial_dvd : primorial B ∣ n ↔ ∀ p ∈ bases B, p ∣ n := by
  refine ⟨fun h p hp => (dvd_prod_of_mem (fun m => m) hp).trans h,?_⟩
  intro h
  suffices ∀ T ⊆ bases B, (∏ q ∈ T, q) ∣ n from this _ (Subset.refl _)
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hpt ih =>
    intro ht
    have hp := ht (mem_insert_self ..)
    have hs : T ⊆ bases B := fun _ ha => ht (mem_insert_of_mem ha)
    have hc : Nat.Coprime p (∏ q ∈ T, q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      exact (Nat.coprime_primes (mem_bases.mp hp).1 (mem_bases.mp (hs hq)).1).mpr
        (fun he => hpt (he.symm ▸ hq))
    rw [prod_insert hpt]
    exact hc.mul_dvd_of_dvd_of_dvd (h p hp) (ih hs)

theorem factor (B : ℕ) : primorial B * multiplier B = clear B :=
  Nat.mul_div_cancel' (primorial_dvd.mpr fun _ hp => clears (mem_filter.mp hp).1)

theorem primorial_pos (B : ℕ) : 0 < primorial B := by
  apply prod_pos
  exact fun _ hp => (mem_bases.mp hp).1.pos

theorem mass_eq (hs : S ⊆ Icc 2 B) :
    (clear B : ℚ) * mass S = (bill (clear B) S : ℚ) := by
  unfold mass bill
  rw [mul_sum,Nat.cast_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [Nat.cast_div (clears (hs hn)) (by
    have := (mem_Icc.mp (hs hn)).1
    exact_mod_cast (show n ≠ 0 by omega)), ← mul_div_assoc,mul_one]

theorem integral_iff (hs : S ⊆ Icc 2 B) :
    (∃ m : ℕ, (multiplier B : ℚ) * mass S = m) ↔ ∀ p ∈ bases B, p ∣ bill (clear B) S := by
  have pos : (primorial B : ℚ) ≠ 0 := by exact_mod_cast (primorial_pos B).ne'
  rw [← primorial_dvd,dvd_def]
  apply exists_congr
  intro m
  rw [← mul_right_inj' pos, ← mul_assoc, ← Nat.cast_mul,factor,mass_eq hs,← Nat.cast_mul]
  exact Nat.cast_inj

/-- For each maximal power P the surviving terms are reciprocals of n/P. -/
def residue (B p : ℕ) (S : Finset ℕ) : ZMod p :=
  ∑ n ∈ S.filter (fun n => peak B p ∣ n), ((n / peak B p : ℕ) : ZMod p)⁻¹

theorem residue_iff (hp : p ∈ bases B) (hs : S ⊆ Icc 2 B) :
    residue B p S = 0 ↔ p ∣ bill (clear B) S := by
  let : Fact p.Prime := ⟨(mem_bases.mp hp).1⟩
  let P := peak B p
  let T := S.filter (fun n => P ∣ n)
  have unit : ((clear B / P : ℕ) : ZMod p) ≠ 0 :=
    fun h => peak_unit hp ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have eq : ((clear B / P : ℕ) : ZMod p) * residue B p S = (bill (clear B) T : ZMod p) := by
    unfold residue bill
    rw [mul_sum,Nat.cast_sum]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hm,hd⟩ := mem_filter.mp hn
    have he : clear B / P = (clear B / n) * (n / P) := by
      symm
      have pos : P ≠ 0 := by have := (mem_Icc.mp (peak_facts hp).2.1).1; unfold P; omega
      apply Nat.eq_div_of_mul_eq_left pos
      rw [mul_assoc,Nat.div_mul_cancel hd,Nat.div_mul_cancel (clears (hs hm))]
    rw [he,Nat.cast_mul] at unit ⊢
    have nz := (mul_ne_zero_iff.mp unit).2
    exact mul_inv_cancel_right₀ nz _
  have discard : p ∣ bill (clear B) T ↔ p ∣ bill (clear B) S :=
    restrict_bill _ (fun n hn bad => by
      by_contra h
      exact bad ((active_iff hp (hs hn)).mp h))
  rw [← discard,← ZMod.natCast_eq_zero_iff,← eq,mul_eq_zero,or_iff_right unit]

theorem grid_iff (hA : 2 ≤ A) : Conflict A B ↔
    ∀ S, Covers A B S → ∀ m : ℕ, (multiplier B : ℚ) * mass S ≠ m := by
  rw [canonical_iff hA]
  constructor
  · exact fun no S cover m hm => no ⟨S,cover,(integral_iff
      (sub_span hA cover.1)).mp ⟨m,hm⟩⟩
  · rintro no ⟨S,cover,h⟩
    obtain ⟨m,hm⟩ := (integral_iff (sub_span hA cover.1)).mpr h
    exact no S cover m hm

theorem inverse_iff (hA : 2 ≤ A) : Conflict A B ↔
    ∀ S, Covers A B S → ∃ p ∈ bases B, residue B p S ≠ 0 := by
  rw [canonical_iff hA]
  constructor
  · intro no S cover
    by_contra! h
    exact no ⟨S,cover,fun p hp => (residue_iff hp (sub_span hA cover.1)).mp (h p hp)⟩
  · rintro yes ⟨S,cover,h⟩
    obtain ⟨p,hp,hn⟩ := yes S cover
    exact hn ((residue_iff hp (sub_span hA cover.1)).mpr (h p hp))

end Gap287.G22
