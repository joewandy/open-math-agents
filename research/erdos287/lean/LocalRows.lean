import MassWindow

/-!
The lcm is universal for the independent prime tests. Divisibility of a
row sum with this denominator implies divisibility for any common multiple.
-/

section
namespace Gap287.G23.LocalRange

open Finset Real

variable {p q A M y C E z : ℕ}

def denominator (M : ℕ) : ℕ := (Icc 2 M).lcm id

theorem clears (n : ℕ) (hn : n ∈ Icc 2 M) : n ∣ denominator M :=
  dvd_lcm (f := id) hn

/-- Transfer a legal row in the direction from the smaller denominator to
a multiple. No condition on prime divisibility of the multiplier is needed. -/
theorem transfer {W : Finset ℕ} (sub : W ⊆ Icc 2 M)
    (all : ∀ n ∈ Icc 2 M, n ∣ E) (test : p ∣ ∑ n ∈ W, denominator M / n) :
    p ∣ ∑ n ∈ W, E / n := by
  have le : denominator M ∣ E := lcm_dvd all
  obtain ⟨d, rfl⟩ := le
  have eq : (∑ n ∈ W, denominator M * d / n) =
      d * (∑ n ∈ W, denominator M / n) := by
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [Nat.mul_comm (denominator M), Nat.mul_div_assoc d (clears n (sub hn))]
  rw [eq]
  exact dvd_mul_of_dvd_right test d

/-- An individual exclusion after passage to the common denominator. -/
def Canonical (M y p : ℕ) : Prop :=
  p.Prime ∧ p ∣ y ∧
    ∀ W : Finset ℕ, W ⊆ Icc 2 M → (∀ n ∈ W, p ∣ n) →
      p ∣ (∑ n ∈ W, denominator M / n) → y ∉ W

theorem Canonical.conditions (ban : Canonical M y p) (mem : y ∈ Icc 2 M) :
    p.Prime ∧ p ∣ denominator M ∧
      ∀ n ∈ Icc 2 M, ¬ p ∣ n → p ∣ denominator M / n := by
  have pd := ban.2.1.trans (clears _ mem)
  refine ⟨ban.1, pd, ?_⟩
  intro n hn free
  apply (ban.1.coprime_iff_not_dvd.mpr free).dvd_of_dvd_mul_left
  rwa [Nat.mul_div_cancel' (clears n hn)]

/-- The conclusion of the independent-choice problem for a single interval. -/
def Independent (A M : ℕ) : Prop :=
  ∃ (P : Finset ℕ) (D : ℕ), (∀ n ∈ Finset.Icc 2 M, n ∣ D) ∧
    (∀ p ∈ P, Nat.Prime p ∧ p ∣ D ∧ ∀ n ∈ Finset.Icc 2 M, ¬ p ∣ n → p ∣ D / n) ∧
    ∀ W : ℕ → Finset ℕ,
      (∀ p ∈ P, W p ⊆ Finset.Icc A M ∧ (∀ n ∈ W p, p ∣ n) ∧
        p ∣ (∑ n ∈ W p, D / n)) →
      ∃ j p q : ℕ, A ≤ j ∧ j + 1 ≤ M ∧ p ∈ P ∧ q ∈ P ∧
        p ∣ j ∧ q ∣ j+1 ∧ j ∉ W p ∧ j+1 ∉ W q

/-- Choose the two primes and the same forbidden pair before seeing the rows. -/
theorem combine (lo : 2 ≤ A) (left : A ≤ z) (right : z + 1 ≤ M)
    (u : Canonical M z p) (v : Canonical M (z+1) q) : Independent A M := by
  refine ⟨{p, q}, denominator M, clears, ?_, ?_⟩
  · intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact u.conditions (mem_Icc.mpr (by omega))
    · exact v.conditions (mem_Icc.mpr (by omega))
  · intro W legal
    have hsub : Icc A M ⊆ Icc 2 M := fun n hn =>
      mem_Icc.mpr ⟨lo.trans (mem_Icc.mp hn).1, (mem_Icc.mp hn).2⟩
    have pm : p ∈ ({p, q} : Finset ℕ) := by simp
    have qm : q ∈ ({p, q} : Finset ℕ) := by simp
    obtain ⟨sp, dp, tp⟩ := legal p pm
    obtain ⟨sq, dq, tq⟩ := legal q qm
    exact ⟨z, p, q, left, right, pm, qm, u.2.1, v.2.1,
      u.2.2 _ (sp.trans hsub) dp tp, v.2.2 _ (sq.trans hsub) dq tq⟩

theorem harmonic (pos : 0 < z) (lo : z ≤ M) (hi : M ≤ 2718*z/1000) :
    (∑ n ∈ Ioc z M, 1 / (n : ℝ)) < 1 := by
  have zp : (0:ℝ) < z := by exact_mod_cast pos
  have mp : (0:ℝ) < M := by exact_mod_cast (pos.trans_le lo)
  apply (window pos lo).trans_lt
  rw [← log_div mp.ne' zp.ne', log_lt_iff_lt_exp (by positivity), div_lt_iff₀ zp]
  have cut : 1000*(M:ℝ) ≤ 2718*z := by
    exact_mod_cast (show 1000*M ≤ 2718*z by omega)
  linarith only [mul_lt_mul_of_pos_right exp_one_gt_d9 zp, cut, zp]

#print axioms clears
#print axioms transfer
#print axioms Canonical.conditions
#print axioms combine
#print axioms harmonic
end Gap287.G23.LocalRange
end
