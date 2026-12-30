import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
A finite certificate for a prohibited site in a modular row.

The bit numbered `r` in a mask represents residue `r` modulo `p`. Start with
the compulsory term `D / a`, then consider each optional term once. A bit absent
at the end rules out every subset requiring it. Only this implication is
needed, so the proof uses a one-sided invariant.

All operations in the checker reduce in the kernel. Keeping the mask in the
form `(1 <<< p) - 1` avoids the kernel size guard on exponentiation at large
moduli. The proof may rewrite it as `2 ^ p - 1` symbolically.
-/

namespace Gap287.G27

/-- Keep the old residues and add a copy shifted cyclically by `w`, where
the checker supplies `w < p`. -/
def rowStep (p w B : ℕ) : ℕ :=
  B ||| ((B <<< w) &&& ((1 <<< p) - 1)) ||| (B >>> (p - w))

/-- Start with the compulsory site and process optional positive indices
in `[lo, k]`. The index zero contributes zero under natural division. -/
def rowMask (p D lo a : ℕ) : ℕ → ℕ
  | 0 => 1 <<< ((D / a) % p)
  | k + 1 =>
    let B := rowMask p D lo a k
    if lo ≤ k + 1 ∧ k + 1 ≠ a then
      rowStep p (D / (k + 1) % p) B
    else B

/-- Return true if no modular zero can include `a`. This is a sufficient
exclusion test. For `a` outside the interval the soundness claim is vacuous. -/
def rowExcluded (p D lo K a : ℕ) : Bool :=
  !(rowMask p D lo a K).testBit 0

private theorem rowStep_keep {p w B i : ℕ} (h : B.testBit i = true) :
    (rowStep p w B).testBit i = true := by
  simp only [rowStep, Nat.testBit_or, h, Bool.true_or]

private theorem rowStep_add {p B n w : ℕ} (hp : 0 < p)
    (h : B.testBit (n % p) = true) :
    (rowStep p (w % p) B).testBit ((n + w) % p) = true := by
  have hn := Nat.mod_lt n hp
  have hw := Nat.mod_lt w hp
  rw [Nat.add_mod]
  simp only [rowStep, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases hs : n % p + w % p < p
  · rw [Nat.mod_eq_of_lt hs]
    have hge : n % p + w % p ≥ w % p := by omega
    simp [hs, hge, h]
  · have ge : n % p + w % p ≥ p := by omega
    have lt : n % p + w % p - p < p := by omega
    rw [Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt lt]
    have heq : p - w % p + (n % p + w % p - p) = n % p := by omega
    simp [heq, h]

private theorem rowMask_contains {p D lo K a : ℕ} (hp : 0 < p)
    {J : Finset ℕ} (hJ : J ⊆ Finset.Icc lo K) (ha : a ∉ J) :
    (rowMask p D lo a K).testBit ((D / a + ∑ j ∈ J, D / j) % p) = true := by
  induction K generalizing J with
  | zero =>
    have hz : (∑ j ∈ J, D / j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj0 := (Finset.mem_Icc.mp (hJ hj)).2
      simp [Nat.eq_zero_of_le_zero hj0]
    simp [hz, rowMask, Nat.testBit_shiftLeft, Nat.testBit_zero]
  | succ k ih =>
    by_cases hk : k + 1 ∈ J
    · have hsub : J.erase (k + 1) ⊆ Finset.Icc lo k := by
        intro j hj
        obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
        obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hJ hj)
        exact Finset.mem_Icc.mpr ⟨hl, by omega⟩
      have hbit := ih hsub (fun h => ha (Finset.mem_erase.mp h).2)
      have hstep : lo ≤ k + 1 ∧ k + 1 ≠ a :=
        ⟨(Finset.mem_Icc.mp (hJ hk)).1, fun he => ha (he ▸ hk)⟩
      rw [← Finset.sum_erase_add J (fun j => D / j) hk, ← Nat.add_assoc]
      simp only [rowMask, if_pos hstep]
      exact rowStep_add hp hbit
    · have hsub : J ⊆ Finset.Icc lo k := by
        intro j hj
        obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hJ hj)
        have hne : j ≠ k + 1 := fun he => hk (he ▸ hj)
        exact Finset.mem_Icc.mpr ⟨hl, by omega⟩
      have hbit := ih hsub ha
      simp only [rowMask]
      split
      · exact rowStep_keep hbit
      · exact hbit

/-- No positive modulus can exclude a site in an actual zero-sum subset.
Primality and exact divisibility of `D` by the indices are unnecessary. -/
theorem rowExcluded_sound {p D lo K a : ℕ} (hp : 0 < p)
    {J : Finset ℕ} (hJ : J ⊆ Finset.Icc lo K) (ha : a ∈ J)
    (hd : p ∣ ∑ j ∈ J, D / j) : rowExcluded p D lo K a = false := by
  have hs : J.erase a ⊆ Finset.Icc lo K := (Finset.erase_subset a J).trans hJ
  have hbit := rowMask_contains (D := D) hp hs (Finset.notMem_erase a J)
  rw [Nat.add_comm, Finset.sum_erase_add J (fun j => D / j) ha,
    Nat.mod_eq_zero_of_dvd hd] at hbit
  simp [rowExcluded, hbit]

/-- Apply a concrete `by decide +kernel` certificate to a modular row. -/
theorem rowExcluded_notMem {p D lo K a : ℕ} (hp : 0 < p)
    (hcheck : rowExcluded p D lo K a = true)
    {J : Finset ℕ} (hJ : J ⊆ Finset.Icc lo K) (hd : p ∣ ∑ j ∈ J, D / j) :
    a ∉ J := by
  intro ha
  have hf := rowExcluded_sound hp hJ ha hd
  rw [hcheck] at hf
  contradiction

#print axioms rowExcluded_sound
#print axioms rowExcluded_notMem
end Gap287.G27

