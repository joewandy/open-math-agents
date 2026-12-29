import Exclusion
import Mathlib.Data.Int.GCD

/-!
Finite part of the simultaneous construction in notes/completion.md.

The inputs still needed for a given interval are the choice of disjoint
eligible rows with inverse-sum coverage, the final core with central grid
coverage, and the two bounds on the available mass. The location and
number of exceptional sites next to the initial tail require separate
estimates. This file proves the finite transfer from those hypotheses.
-/

open Finset
namespace Gap287

/-- A signed amount whose product with the grid denominator is integral. -/
def OnGrid (m : ℕ) (x : ℝ) : Prop :=
  ∃ z : ℤ, (m : ℝ) * x = (z : ℝ)

/-- Each residue modulo p can be realized by the cleared mass of a subset. -/
def CoversResidues (m p : ℕ) (row : Finset ℕ) : Prop :=
  ∀ z : ℤ, ∃ B ⊆ row, ∃ k : ℤ, (m : ℝ) * mass B = (z : ℝ) + (p : ℝ) * (k : ℝ)

/-- Modular coverage in the cofactor coordinates. The integers r j represent
inverses of the chosen denominators modulo p. -/
def InverseCoverage (p : ℕ) (J : Finset ℕ) : Prop :=
  ∀ z : ℤ, ∃ B ⊆ J, ∃ r : ℕ → ℤ,
    (∀ j ∈ B, ∃ k : ℤ, (j : ℤ) * r j = 1 + (p : ℤ) * k) ∧
    ∃ k : ℤ, ∑ j ∈ B, r j = z + (p : ℤ) * k

/-- The core only needs to represent grid points in its central third. -/
def CentralCoverage (D : ℕ) (core : Finset ℕ) : Prop :=
  ∀ y : ℝ, OnGrid D y → mass core / 3 ≤ y → y ≤ 2 * mass core / 3 →
    ∃ C ⊆ core, mass C = y

/-- The initial excess belongs to the grid of any common denominator. -/
theorem excess_on_grid {m : ℕ} {s : Finset ℕ}
    (h : ∀ n ∈ s, 0 < n ∧ n ∣ m) : OnGrid m (mass s - 1) := by
  refine ⟨((∑ n ∈ s, m / n : ℕ) : ℤ) - (m : ℤ), ?_⟩
  simp only [mass, mul_sub, mul_one, mul_sum, Int.cast_sub, Int.cast_sum,
    Int.cast_natCast, Nat.cast_sum]
  apply congrArg (fun x : ℝ => x - (m : ℝ))
  refine sum_congr rfl fun n hn => ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast (h n hn).1
  rw [← mul_div_assoc, mul_one, div_eq_iff hn'.ne', eq_comm]
  exact_mod_cast Nat.div_mul_cancel (h n hn).2

private theorem clear_inverses {H p : ℕ} {B : Finset ℕ} {r : ℕ → ℤ}
    (hd : ∀ j ∈ B, 0 < j ∧ j ∣ H)
    (hi : ∀ j ∈ B, ∃ k : ℤ, (j : ℤ) * r j = 1 + (p : ℤ) * k) :
    ∃ k : ℤ, (H : ℝ) * mass B =
      (H : ℝ) * ((∑ j ∈ B, r j : ℤ) : ℝ) + (p : ℝ) * (k : ℝ) := by
  induction B using Finset.induction_on with
  | empty => exact ⟨0, by simp [mass]⟩
  | @insert j B hj ih =>
    obtain ⟨k, hk⟩ := ih (fun i h => hd i (mem_insert_of_mem h))
      (fun i h => hi i (mem_insert_of_mem h))
    obtain ⟨hjpos, t, ht⟩ := hd j (mem_insert_self ..)
    obtain ⟨u, hu⟩ := hi j (mem_insert_self ..)
    have hu' : (j : ℝ) * (r j : ℝ) = 1 + (p : ℝ) * (u : ℝ) := by exact_mod_cast hu
    have hterm : (H : ℝ) * (1 / (j : ℝ)) = t := by
      have hj' : (0 : ℝ) < j := by exact_mod_cast hjpos
      rw [ht, Nat.cast_mul]
      field_simp
    have hs : mass (insert j B) = 1 / (j : ℝ) + mass B := by
      unfold mass
      rw [sum_insert hj]
    refine ⟨k - (t : ℤ) * u, ?_⟩
    rw [hs, mul_add, hterm, hk, sum_insert hj, ht]
    push_cast
    linear_combination -(t : ℝ) * hu'

/-- With m = d H and H invertible modulo p, inverse sums on cofactors
dividing H give the required cleared residues on the row of multiples dj. -/
theorem InverseCoverage.dilate {d H p : ℕ} {J : Finset ℕ}
    (hcov : InverseCoverage p J) (hd : 0 < d) (hcop : H.Coprime p)
    (hdiv : ∀ j ∈ J, 0 < j ∧ j ∣ H) :
    CoversResidues (d * H) p (J.image (fun j => d * j)) := by
  intro z
  let a := Nat.gcdA H p
  let b := Nat.gcdB H p
  have hbez : (H : ℝ) * (a : ℝ) + (p : ℝ) * (b : ℝ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab H p
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact_mod_cast h.symm
  obtain ⟨B, hB, r, hi, t, hs⟩ := hcov (a * z)
  obtain ⟨k, hk⟩ := clear_inverses (fun j hj => hdiv j (hB hj)) hi
  refine ⟨B.image (fun j => d * j), image_subset_image hB,
    (H : ℤ) * t + k - b * z, ?_⟩
  have hscale : (d : ℝ) * mass (B.image (fun j => d * j)) = mass B := by
    have inj : Function.Injective (fun j : ℕ => d * j) :=
      fun _ _ h => mul_left_cancel₀ hd.ne' h
    unfold mass
    rw [sum_image inj.injOn, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hj' : (0 : ℝ) < j := by exact_mod_cast (hdiv j (hB hj)).1
    rw [Nat.cast_mul]
    field_simp
  rw [Nat.cast_mul, mul_comm (d : ℝ), mul_assoc, hscale, hk, hs]
  push_cast
  linear_combination (z : ℝ) * hbez

/-- Each step removes one prime factor from the grid denominator.
The last argument is the union of the as yet unused eligible rows. -/
inductive RowChain (D : ℕ) : ℕ → Finset ℕ → Prop where
  | done (hD : 0 < D) : RowChain D D ∅
  | step {p m : ℕ} {row rest : Finset ℕ} (hp : p.Prime)
      (sep : Disjoint row rest) (cover : CoversResidues (p * m) p row)
      (tail : RowChain D m rest) : RowChain D (p * m) (row ∪ rest)

/-- The prime-power construction tracks divisibility so that different
rows and the final core are automatically disjoint. -/
structure PowerRows (D m : ℕ) (rows : Finset ℕ) : Prop where
  chain : RowChain D m rows
  factor : D ∣ m
  sites : ∀ n ∈ rows, n ∣ m ∧ ¬n ∣ D

theorem PowerRows.done {D : ℕ} (hD : 0 < D) : PowerRows D D ∅ :=
  ⟨.done hD, dvd_refl _, by simp⟩

/-- Prepend the row with exact power p^(e+1). Every later site divides
p^e H. A new site is divisible by p^(e+1), which cannot divide p^e H. -/
theorem PowerRows.prepend {D p e H : ℕ} {J rest : Finset ℕ}
    (tail : PowerRows D (p^e * H) rest) (hp : p.Prime) (hH : ¬p ∣ H)
    (hJ : ∀ j ∈ J, j ∣ D ∧ ¬p ∣ j) (cover : InverseCoverage p J) :
    PowerRows D (p^(e+1) * H) (J.image (fun j => p^(e+1) * j) ∪ rest) := by
  let row := J.image (fun j => p^(e+1) * j)
  have hdiv (j) (hj : j ∈ J) : 0 < j ∧ j ∣ H := by
    obtain ⟨hd, hu⟩ := hJ j hj
    have hc := (hp.coprime_iff_not_dvd.mpr hu).symm.pow_right e
    exact ⟨Nat.pos_of_ne_zero (fun h => hu (by rw [h]; exact dvd_zero _)),
      hc.dvd_of_dvd_mul_left (hd.trans tail.factor)⟩
  have hrow (n) (hn : n ∈ row) : n ∣ p^(e+1) * H ∧ ¬n ∣ p^e * H := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    refine ⟨Nat.mul_dvd_mul_left _ (hdiv j hj).2, fun h => hH ?_⟩
    have h' : p^(e+1) ∣ p^e * H := (dvd_mul_right _ j).trans h
    rwa [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos e)] at h'
  have hm : p^e * H ∣ p^(e+1) * H := by
    rw [pow_succ', mul_assoc]
    exact dvd_mul_left ..
  have sep : Disjoint row rest := disjoint_left.mpr fun n hn hr =>
    (hrow n hn).2 (tail.sites n hr).1
  refine ⟨?_, tail.factor.trans hm, ?_⟩
  · have cov : CoversResidues (p^(e+1) * H) p row :=
      cover.dilate (pow_pos hp.pos _) (hp.coprime_iff_not_dvd.mpr hH).symm hdiv
    change RowChain D (p^(e+1) * H) (row ∪ rest)
    rw [pow_succ', mul_assoc] at cov ⊢
    exact .step hp sep cov tail.chain
  · intro n hn
    rcases mem_union.mp hn with h | h
    · exact ⟨(hrow n h).1, fun hd => (hrow n h).2 (hd.trans tail.factor)⟩
    · exact ⟨(tail.sites n h).1.trans hm, (tail.sites n h).2⟩

theorem PowerRows.disjoint_core {D m : ℕ} {rows core : Finset ℕ}
    (h : PowerRows D m rows) (hc : ∀ n ∈ core, n ∣ D) : Disjoint rows core :=
  disjoint_left.mpr fun n hn h' => (h.sites n hn).2 (hc n h')

private theorem mass_union_of_disjoint {B C : Finset ℕ} (h : Disjoint B C) :
    mass (B ∪ C) = mass B + mass C := by
  unfold mass
  rw [sum_union h]

/-- One row cancels the numerator modulo p, leaving a signed integer on
the grid with one fewer factor of p. -/
theorem CoversResidues.clear {p m : ℕ} {row : Finset ℕ} {x : ℝ}
    (cover : CoversResidues (p * m) p row) (hp : 0 < p)
    (start : OnGrid (p * m) x) : ∃ B ⊆ row, OnGrid m (x - mass B) := by
  obtain ⟨z, hz⟩ := start
  obtain ⟨B, hB, k, hk⟩ := cover z
  refine ⟨B, hB, -k, ?_⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  apply mul_left_cancel₀ hp'.ne'
  push_cast at hz hk ⊢
  linear_combination hz - hk

/-- Descend through all rows. A row is used only once. -/
theorem RowChain.descend {D m : ℕ} {rows : Finset ℕ} {x : ℝ}
    (chain : RowChain D m rows) (start : OnGrid m x) :
    ∃ B ⊆ rows, OnGrid D (x - mass B) := by
  induction chain generalizing x with
  | done _ => exact ⟨∅, Subset.rfl, by simpa [mass] using start⟩
  | step hp sep cover _ ih =>
    obtain ⟨B, hB, h⟩ := cover.clear hp.pos start
    obtain ⟨C, hC, hc⟩ := ih h
    refine ⟨B ∪ C, union_subset_union hB hC, ?_⟩
    rw [mass_union_of_disjoint (Disjoint.mono hB hC sep), ← sub_sub]
    exact hc

/-- The total possible row loss controls the lower end of the target
interval. Any subset of the rows has nonnegative mass, which controls
the upper end. Thus the final core realizes the exact remainder. -/
theorem RowChain.realize {D m : ℕ} {rows core : Finset ℕ} {x : ℝ}
    (chain : RowChain D m rows) (sep : Disjoint rows core)
    (complete : CentralCoverage D core) (start : OnGrid m x)
    (lo : mass core / 3 ≤ x - mass rows) (hi : x ≤ 2 * mass core / 3) :
    ∃ B ⊆ rows ∪ core, mass B = x := by
  obtain ⟨B, hB, h⟩ := chain.descend start
  have hle : mass B ≤ mass rows := by
    unfold mass
    exact sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => by positivity)
  have hnonneg : 0 ≤ mass B := by
    unfold mass
    exact sum_nonneg (fun _ _ => by positivity)
  obtain ⟨C, hC, hc⟩ := complete _ h
    (lo.trans (sub_le_sub_left hle x)) ((sub_le_self x hnonneg).trans hi)
  refine ⟨B ∪ C, union_subset_union hB hC, ?_⟩
  rw [mass_union_of_disjoint (Disjoint.mono hB hC sep), hc]
  ring

/-- Realize the excess by removing available sites, leaving mass one. -/
theorem RowChain.remove_excess {D m : ℕ} {rows core s : Finset ℕ}
    (chain : RowChain D m rows) (sep : Disjoint rows core)
    (complete : CentralCoverage D core) (avail : rows ∪ core ⊆ s)
    (start : OnGrid m (mass s - 1))
    (lo : mass core / 3 ≤ mass s - 1 - mass rows)
    (hi : mass s - 1 ≤ 2 * mass core / 3) :
    ∃ B ⊆ rows ∪ core, mass (s \ B) = 1 := by
  obtain ⟨B, hB, hm⟩ := chain.realize sep complete start lo hi
  refine ⟨B, hB, ?_⟩
  have hsub : B ⊆ s := hB.trans avail
  have hsum : mass (s \ B) + mass B = mass s := by
    unfold mass
    exact sum_sdiff hsub
  linarith

/-- Deleting even sites from the complement of the tail cannot create
an adjacent pair of omissions with both sites outside the tail. -/
theorem adjacent_omissions {I T B : Finset ℕ} {i : ℕ}
    (even : ∀ n ∈ B, 2 ∣ n) (hi : i ∈ I) (hj : i + 1 ∈ I)
    (mi : i ∉ (I \ T) \ B) (mj : i + 1 ∉ (I \ T) \ B) :
    (i ∈ T ∧ i + 1 ∈ T) ∨ (i ∈ T ∧ i + 1 ∈ B) ∨ (i ∈ B ∧ i + 1 ∈ T) := by
  have removed : ∀ n ∈ I, n ∉ (I \ T) \ B → n ∉ T → n ∈ B := by
    intro n hn hm ht
    by_contra h
    exact hm (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hn, ht⟩, h⟩)
  by_cases h : i ∈ T
  · by_cases h' : i + 1 ∈ T
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr (Or.inl ⟨h, removed _ hj mj h'⟩)
  · have hb := removed _ hi mi h
    refine Or.inr (Or.inr ⟨hb, ?_⟩)
    by_contra h'
    have := even _ hb
    have := even _ (removed _ hj mj h')
    omega

/-- Apply the construction to an interval with the initial tail T removed.
Here X contains all eligible sites next to T. In the paper application,
the only such sites are in the exceptional rows. The conclusion keeps N,
represents one exactly, and locates every pair of adjacent omissions. -/
theorem complete_interval {a N D m : ℕ} {T rows core X : Finset ℕ}
    (ha : 1 < a) (haN : a ≤ N) (hN : N ∉ T) (keep : N ∉ rows ∪ core)
    (den : ∀ n ∈ Icc a N \ T, n ∣ m)
    (chain : RowChain D m rows) (sep : Disjoint rows core)
    (complete : CentralCoverage D core) (avail : rows ∪ core ⊆ Icc a N \ T)
    (lo : mass core / 3 ≤ mass (Icc a N \ T) - 1 - mass rows)
    (hi : mass (Icc a N \ T) - 1 ≤ 2 * mass core / 3)
    (even : ∀ n ∈ rows ∪ core, 2 ∣ n)
    (near : ∀ n ∈ rows ∪ core, n - 1 ∈ T ∨ n + 1 ∈ T → n ∈ X) :
    ∃ s ⊆ Icc a N \ T, N ∈ s ∧ mass s = 1 ∧
      ∀ i, a ≤ i → i < N → i ∉ s → i + 1 ∉ s →
        (i ∈ T ∧ i + 1 ∈ T) ∨ (i ∈ T ∧ i + 1 ∈ X) ∨ (i ∈ X ∧ i + 1 ∈ T) := by
  have hstart : OnGrid m (mass (Icc a N \ T) - 1) := by
    apply excess_on_grid
    intro n hn
    have hle := (mem_Icc.mp (mem_sdiff.mp hn).1).1
    exact ⟨by omega, den n hn⟩
  obtain ⟨B, hB, hm⟩ := chain.remove_excess sep complete avail hstart lo hi
  refine ⟨(Icc a N \ T) \ B, sdiff_subset, ?_, hm, ?_⟩
  · exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_Icc.mpr ⟨haN, le_rfl⟩, hN⟩,
      fun h => keep (hB h)⟩
  · intro i hai hi mi mj
    have h₁ : i ∈ Icc a N := mem_Icc.mpr ⟨hai, hi.le⟩
    have h₂ : i + 1 ∈ Icc a N := mem_Icc.mpr ⟨by omega, by omega⟩
    rcases adjacent_omissions (fun n hn => even n (hB hn)) h₁ h₂ mi mj with
      h | ⟨ht, hb⟩ | ⟨hb, ht⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨ht, near _ (hB hb) (Or.inl (by simpa using ht))⟩)
    · exact Or.inr (Or.inr ⟨near _ (hB hb) (Or.inr ht), ht⟩)

#print axioms excess_on_grid
#print axioms InverseCoverage.dilate
#print axioms PowerRows.prepend
#print axioms PowerRows.disjoint_core
#print axioms CoversResidues.clear
#print axioms RowChain.descend
#print axioms RowChain.realize
#print axioms RowChain.remove_excess
#print axioms adjacent_omissions
#print axioms complete_interval
end Gap287
