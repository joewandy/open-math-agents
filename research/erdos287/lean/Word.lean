import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite algebra used in notes/word.md. A pigeonhole argument supplies
a nonzero signed pattern with vanishing moments. Such a pattern kills
polynomial differences of the observations. A separate finite argument
chooses subsets of successive families of increments to straddle 1.
There is also a unit-increment coverage lemma for the small-prime variant.
The site placement and the analytic estimates for the increments are
paper arguments.
-/

namespace Gap287.Word

open Finset

noncomputable section

/-- A sufficient finite size for two distinct subsets with the same power sums. -/
theorem power_collision {H k : ℕ} (hH : 0 < H)
    (hbig : (H * H ^ k + 1) ^ k < 2 ^ H) :
    ∃ a b : Finset (Fin H), a ≠ b ∧
      ∀ j < k, (∑ i ∈ a, i.val ^ j) = ∑ i ∈ b, i.val ^ j := by
  let f : Finset (Fin H) → Fin k → Fin (H * H ^ k + 1) := fun a j =>
    ⟨∑ i ∈ a, i.val ^ j.val, by
      apply Nat.lt_succ_of_le
      calc
        _ ≤ ∑ _i ∈ a, H ^ k := sum_le_sum fun i _ =>
          le_trans (Nat.pow_le_pow_left i.isLt.le _) (Nat.pow_le_pow_right hH j.isLt.le)
        _ = a.card * H ^ k := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (card_finset_fin_le a)⟩
  obtain ⟨a, b, hab, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin] using hbig)
  exact ⟨a, b, hab, fun j hj => congrArg Fin.val (congrFun eq ⟨j, hj⟩)⟩

/-- A nonzero pattern, before translating the first nonzero coordinate to zero. -/
theorem signed_pattern {H k : ℕ} (hH : 0 < H)
    (hbig : (H * H ^ k + 1) ^ k < 2 ^ H) :
    ∃ e : Fin H → ℝ, (∃ i, e i ≠ 0) ∧
      (∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1) ∧
      ∀ j < k, (∑ i, e i * (i.val : ℝ) ^ j) = 0 := by
  obtain ⟨a, b, hab, eq⟩ := power_collision hH hbig
  let e : Fin H → ℝ :=
    fun i => (if i ∈ a then 1 else 0) - (if i ∈ b then 1 else 0)
  refine ⟨e, ?_, ?_, ?_⟩
  · by_contra! hz
    apply hab
    ext i
    have h := hz i
    by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp [ha, hb, e] at h ⊢
  · intro i
    by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp [ha, hb, e]
  · intro j hj
    simp only [e, sub_mul, ite_mul, one_mul, zero_mul]
    rw [sum_sub_distrib, ← sum_filter, ← sum_filter, sub_eq_zero]
    simpa using congrArg (Nat.cast : ℕ → ℝ) (eq j hj)

variable {ι τ : Type*}

/-- The finite moment calculation for any polynomial in the index. -/
theorem moment_sum {k : ℕ} (s : Finset ι) (e x : ι → ℝ)
    (hm : ∀ j < k, (∑ i ∈ s, e i * x i ^ j) = 0) (a : ℕ → ℝ) :
    (∑ i ∈ s, e i * (∑ j ∈ range k, a j * x i ^ j)) = 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  simp_rw [mul_left_comm (e _) (a j)]
  rw [← mul_sum, hm j (mem_range.mp hj), mul_zero]

/-- When every offset sees a signed polynomial difference, its aggregate is unchanged. -/
theorem equal_observations {k : ℕ} (s : Finset ι) (offsets : Finset τ)
    (e x : ι → ℝ) (hm : ∀ j < k, (∑ i ∈ s, e i * x i ^ j) = 0)
    (left right : τ → ι → ℝ) (a : τ → ℕ → ℝ)
    (h : ∀ t ∈ offsets, ∀ i ∈ s, left t i - right t i =
      e i * (∑ j ∈ range k, a t j * x i ^ j)) :
    (∑ t ∈ offsets, ∑ i ∈ s, left t i) = ∑ t ∈ offsets, ∑ i ∈ s, right t i := by
  refine sum_congr rfl fun t ht => ?_
  rw [← sub_eq_zero, ← sum_sub_distrib, ← moment_sum s e x hm (a t)]
  exact sum_congr rfl (h t ht)

/-- A single level of increments can leave an arbitrarily chosen positive
    deficit within one step of zero, provided there is enough total increment. -/
theorem tune_level [DecidableEq ι] (pool : Finset ι) (inc : ι → ℝ) (cap : ℝ)
    (hc : ∀ i ∈ pool, inc i ≤ cap) {d : ℝ} (hd : 0 < d)
    (ht : d ≤ ∑ i ∈ pool, inc i) :
    ∃ s ⊆ pool, 0 < d - ∑ i ∈ s, inc i ∧ d - ∑ i ∈ s, inc i ≤ cap := by
  induction pool using Finset.induction_on generalizing d with
  | empty => simp at ht; exact (hd.not_ge ht).elim
  | @insert a pool ha ih =>
    rw [sum_insert ha] at ht
    by_cases h : d ≤ inc a
    · refine ⟨∅, empty_subset _, ?_⟩
      simpa using And.intro hd (h.trans (hc a (mem_insert_self _ _)))
    · obtain ⟨s, hs, h₁, h₂⟩ := ih (fun i hi => hc i (mem_insert_of_mem hi))
        (sub_pos.mpr (lt_of_not_ge h)) (by linarith)
      refine ⟨insert a s, insert_subset_insert a hs, ?_⟩
      rw [sum_insert (fun h' => ha (hs h')), ← sub_sub]
      exact ⟨h₁, h₂⟩

def gain (inc : ℕ → ι → ℝ) (s : ℕ → Finset ι) (n : ℕ) : ℝ :=
  ∑ t ∈ range n, ∑ i ∈ s t, inc t i

/-- The level-by-level choices can be made simultaneously. -/
theorem tune_levels [DecidableEq ι] (n : ℕ) (pool : ℕ → Finset ι)
    (inc : ℕ → ι → ℝ) (cap : ℕ → ℝ) {d : ℝ} (hd : 0 < d) (h₀ : d ≤ cap 0)
    (hc : ∀ t < n, ∀ i ∈ pool t, inc t i ≤ cap (t + 1))
    (ht : ∀ t < n, cap t ≤ ∑ i ∈ pool t, inc t i) :
    ∃ s : ℕ → Finset ι, (∀ t < n, s t ⊆ pool t) ∧
      0 < d - gain inc s n ∧ d - gain inc s n ≤ cap n := by
  induction n with
  | zero => exact ⟨fun _ => ∅, by simp [gain, hd, h₀]⟩
  | succ n ih =>
    obtain ⟨s, hs, h₁, h₂⟩ := ih (fun t h => hc t (Nat.lt_succ_of_lt h))
      (fun t h => ht t (Nat.lt_succ_of_lt h))
    obtain ⟨v, hv, h₃, h₄⟩ := tune_level (pool n) (inc n) (cap (n+1))
      (hc n (Nat.lt_succ_self n)) h₁ (h₂.trans (ht n (Nat.lt_succ_self n)))
    let s' : ℕ → Finset ι := fun t => if t = n then v else s t
    refine ⟨s', ?_, ?_⟩
    · intro t h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | rfl
      · simpa [s', h'.ne] using hs t h'
      · simpa [s'] using hv
    · have hg : gain inc s' (n+1) = gain inc s n + ∑ i ∈ v, inc n i := by
        unfold gain
        rw [sum_range_succ]
        congr 1
        · exact sum_congr rfl fun t ht => by simp [s', (mem_range.mp ht).ne]
        · simp [s']
      rw [hg, ← sub_sub]
      exact ⟨h₃, h₄⟩

/-- Use just one last switch to pass from a strict undershoot to a
    strict overshoot, with both errors below the requested tolerance. -/
theorem bracket [DecidableEq ι] (n : ℕ) (pool : ℕ → Finset ι)
    (inc : ℕ → ι → ℝ) (cap : ℕ → ℝ) {mass step tol : ℝ}
    (hd : mass < 1) (h₀ : 1 - mass ≤ cap 0)
    (hc : ∀ t < n, ∀ i ∈ pool t, inc t i ≤ cap (t + 1))
    (ht : ∀ t < n, cap t ≤ ∑ i ∈ pool t, inc t i)
    (hfin : cap n < step) (htol : step < tol) :
    ∃ s : ℕ → Finset ι, (∀ t < n, s t ⊆ pool t) ∧
      0 < 1 - (mass + gain inc s n) ∧ 1 - (mass + gain inc s n) < tol ∧
      0 < mass + gain inc s n + step - 1 ∧ mass + gain inc s n + step - 1 < tol := by
  obtain ⟨s, hs, h₁, h₂⟩ := tune_levels n pool inc cap (sub_pos.mpr hd) h₀ hc ht
  exact ⟨s, hs, by linarith, by linarith, by linarith, by linarith⟩

/-- A convex relaxation can make the mean mass exactly one. -/
theorem mix {a b : ℝ} (ha : a < 1) (hb : 1 < b) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ p * a + (1 - p) * b = 1 := by
  have h : 0 < b - a := by linarith
  refine ⟨(b - 1) / (b - a), div_pos (by linarith) h, (div_lt_one h).mpr (by linarith), ?_⟩
  apply mul_right_cancel₀ h.ne'
  rw [add_mul, sub_mul, one_mul, sub_mul, mul_right_comm _ a, mul_right_comm _ b,
    div_mul_cancel₀ _ h.ne']
  ring

variable {q : ℕ}

private def subsums (pool : Finset ι) (inc : ι → ZMod q) : Finset (ZMod q) :=
  pool.powerset.image fun s => ∑ i ∈ s, inc i

private theorem full_of_closed [NeZero q] {u : ZMod q} (hu : IsUnit u)
    (pool : Finset ι) (inc : ι → ZMod q)
    (hc : ∀ z ∈ subsums pool inc, u + z ∈ subsums pool inc) (z : ZMod q) :
    z ∈ subsums pool inc := by
  have hm : ∀ n : ℕ, (n : ZMod q) * u ∈ subsums pool inc := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact mem_image.mpr ⟨∅, mem_powerset.mpr (empty_subset _), sum_empty⟩
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm]
      exact hc _ ih
  have h := hm (z * u⁻¹).val
  rwa [ZMod.natCast_zmod_val, mul_assoc, ZMod.inv_mul_of_unit _ hu, mul_one] at h

private theorem subsum_size [NeZero q] [DecidableEq ι] (pool : Finset ι)
    (inc : ι → ZMod q) (hu : ∀ i ∈ pool, IsUnit (inc i)) (z : ZMod q)
    (hz : z ∉ subsums pool inc) : pool.card + 1 ≤ (subsums pool inc).card := by
  induction pool using Finset.induction_on with
  | empty => simp [subsums]
  | @insert a pool ha ih =>
    have sub : subsums pool inc ⊆ subsums (insert a pool) inc :=
      image_subset_image (powerset_mono.mpr (subset_insert _ _))
    have old := ih (fun i hi => hu i (mem_insert_of_mem hi)) (fun h => hz (sub h))
    have lt : subsums pool inc ⊂ subsums (insert a pool) inc := by
      refine ⟨sub, ?_⟩
      intro rev
      apply hz
      apply sub
      refine full_of_closed (hu a (mem_insert_self ..)) pool inc ?_ z
      intro x hx
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
      apply rev
      refine mem_image.mpr ⟨insert a s, mem_powerset.mpr (insert_subset_insert a
        (mem_powerset.mp hs)), ?_⟩
      exact sum_insert (fun h => ha (mem_powerset.mp hs h))
    rw [card_insert_of_notMem ha]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt old (card_lt_card lt))

/-- For a nonzero modulus q, at least q−1 independently available unit
    increments suffice to reach every residue, with repetitions of values
    allowed at distinct indices. This includes composite moduli. -/
theorem unit_coverage [NeZero q] [DecidableEq ι] (pool : Finset ι)
    (inc : ι → ZMod q) (hu : ∀ i ∈ pool, IsUnit (inc i)) (hc : q ≤ pool.card + 1)
    (z : ZMod q) : ∃ s ⊆ pool, ∑ i ∈ s, inc i = z := by
  have h : z ∈ subsums pool inc := by
    by_contra hz
    have lt : subsums pool inc ⊂ univ := ⟨subset_univ _, fun rev => hz (rev (mem_univ z))⟩
    have hlt := card_lt_card lt
    rw [card_univ, ZMod.card] at hlt
    exact hlt.not_ge (hc.trans (subsum_size pool inc hu z hz))
  obtain ⟨s, hs, he⟩ := mem_image.mp h
  exact ⟨s, mem_powerset.mp hs, he⟩

#print axioms power_collision
#print axioms signed_pattern
#print axioms moment_sum
#print axioms equal_observations
#print axioms tune_level
#print axioms tune_levels
#print axioms bracket
#print axioms mix
#print axioms unit_coverage

end
end Gap287.Word
