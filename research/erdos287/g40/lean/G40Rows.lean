import G40Core

open Finset
namespace Gap287.G40
set_option maxHeartbeats 2000000

def row (X : Finset ℕ) (p : ℕ) := X.filter fun n => p ∣ n

def rowCode (B : ℕ) (X : Finset ℕ) (p : ℕ) : ℕ :=
  ∑ n ∈ row X p, B / (n / p)

/-- Finite hypotheses on the chosen large primes and common denominators.
    The analytic cutoff estimates are outside this certificate. -/
structure Rows (m N P B : ℕ) (T S : Finset ℕ) : Prop where
  base : B ∣ P
  inside : T ⊆ Icc m N
  prime : ∀ p ∈ S, p.Prime
  unit : ∀ p ∈ S, ¬p ∣ P
  cover : ∀ n ∈ Icc m N, n ∈ T ↔ ∃ p ∈ S, p ∣ n
  unique : ∀ n ∈ Icc m N, ∀ p ∈ S, ∀ q ∈ S, p ∣ n → q ∣ n → p = q
  small : ∀ n ∈ Icc m N, ∀ p ∈ S, p ∣ n → n / p ∣ B

variable {m N P B p : ℕ} {X Y S T W : Finset ℕ}

theorem rowMass (hp : ∀ n ∈ X, 0 < n) (hd : ∀ n ∈ X, p ∣ n → n / p ∣ B) :
    (p : ℝ) * B * mass (row X p) = rowCode B X p := by
  rw [mass, rowCode, mul_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro n hn
  obtain ⟨h, g⟩ := mem_filter.mp hn
  have pos : (0 : ℝ) < n := by exact_mod_cast hp n h
  have key : B / (n / p) * n = p * B := by
    calc
      _ = B / (n / p) * ((n / p) * p) :=
        congrArg (B / (n / p) * ·) (Nat.div_mul_cancel g).symm
      _ = _ := by rw [← mul_assoc, Nat.div_mul_cancel (hd n h g), mul_comm]
  rw [← mul_div_assoc, mul_one, div_eq_iff pos.ne', eq_comm]
  exact_mod_cast key

/-- Clear the complement by its own product, a unit at the prime. -/
theorem rowNecessary (r : Rows m N P B T S) (hm : 0 < m)
    (hx : X ⊆ Icc m N) (g : grid P X) (hp : p ∈ S) : p ∣ rowCode B X p := by
  let L := X \ row X p
  let A := ∏ n ∈ L, n
  have pp := r.prime p hp
  have un : ¬p ∣ A := by
    apply prodAvoids pp
    intro n hn bad
    obtain ⟨inX, out⟩ := mem_sdiff.mp hn
    exact out (mem_filter.mpr ⟨inX, bad⟩)
  have pos (n : ℕ) (hn : n ∈ X) : 0 < n := hm.trans_le (mem_Icc.mp (hx hn)).1
  have a : (A : ℝ) * mass L = code A L :=
    codeMass (fun n h => pos n (mem_sdiff.mp h).1) (fun _ h => dvd_prod_of_mem id h)
  have b := rowMass (p := p) pos (fun n hn => r.small n (hx hn) p hp)
  have split : mass L + mass (row X p) = mass X := massDiff (filter_subset ..)
  obtain ⟨z, gz⟩ := g
  have relation : P * A * rowCode B X p + P * (p * B) * code A L = A * (p * B) * z := by
    have eq : (P : ℝ) * A * (rowCode B X p : ℝ) + P * ((p : ℝ) * B) * (code A L : ℝ) =
        A * ((p : ℝ) * B) * (z : ℝ) := by
      rw [← b, ← a, ← gz, ← split]
      ring
    exact_mod_cast eq
  have dp : p ∣ P * (p * B) * code A L :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right p B) P) _
  have da : p ∣ A * (p * B) * z :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right p B) A) _
  rw [← relation] at da
  have hit := pp.dvd_mul.mp ((Nat.dvd_add_iff_left dp).mpr da)
  exact hit.resolve_left fun bad => (pp.dvd_mul.mp bad).elim (r.unit p hp) un

theorem rowsMass (r : Rows m N P B T S) (hm : 0 < m) (hy : Y ⊆ T)
    (ok : ∀ p ∈ S, p ∣ rowCode B Y p) :
    (B : ℝ) * mass Y = ↑(∑ p ∈ S, rowCode B Y p / p) := by
  have allRows : S.biUnion (row Y) = Y := by
    ext n
    constructor
    · intro hn
      obtain ⟨p, _, h⟩ := mem_biUnion.mp hn
      exact (mem_filter.mp h).1
    · intro hn
      obtain ⟨p, hp, hd⟩ := (r.cover n (r.inside (hy hn))).mp (hy hn)
      exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hn,hd⟩⟩
  have disj : (↑S : Set ℕ).PairwiseDisjoint (row Y) := by
    intro p hp q hq hne
    apply disjoint_left.mpr
    intro n hn hn'
    obtain ⟨inY, a⟩ := mem_filter.mp hn
    exact hne (r.unique n (r.inside (hy inY)) p hp q hq a (mem_filter.mp hn').2)
  have sumRow : mass Y = ∑ p ∈ S, mass (row Y p) := by
    conv_lhs => rw [← allRows]
    exact sum_biUnion disj
  rw [sumRow, mul_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro p hp
  have pp : (0 : ℝ) < p := by exact_mod_cast (r.prime p hp).pos
  apply mul_left_cancel₀ pp.ne'
  rw [← mul_assoc, rowMass (fun n h => hm.trans_le (mem_Icc.mp (r.inside (hy h))).1)
    (fun n h => r.small n (r.inside (hy h)) p hp)]
  exact_mod_cast (Nat.mul_div_cancel' (ok p hp)).symm

/-- The global grid test splits on exactly this pair W,Y of ordinary and short sites. -/
theorem gridRows (r : Rows m N P B T S) (hm : 0 < m) (hw : W ⊆ Icc m N \ T)
    (hy : Y ⊆ T) :
    grid P (W ∪ Y) ↔ grid P W ∧ ∀ p ∈ S, p ∣ rowCode B Y p := by
  have hd : Disjoint W Y :=
    disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (hw h)).2 (hy h'))
  constructor
  · intro g
    have ok (p : ℕ) (hp : p ∈ S) : p ∣ rowCode B Y p := by
      have hx : W ∪ Y ⊆ Icc m N := union_subset
        (fun _ h => (mem_sdiff.mp (hw h)).1) (fun _ h => r.inside (hy h))
      have same : row (W ∪ Y) p = row Y p := by
        ext n
        simp only [row, mem_filter, mem_union]
        exact ⟨fun ⟨h,div⟩ => ⟨h.resolve_left (fun w => (mem_sdiff.mp (hw w)).2
          ((r.cover n (mem_sdiff.mp (hw w)).1).mpr ⟨p,hp,div⟩)), div⟩,
          fun ⟨h,div⟩ => ⟨Or.inr h,div⟩⟩
      have need := rowNecessary r hm hx g hp
      rw [rowCode, same] at need
      exact need
    have gg := gridDiff (subset_union_right (s₁ := W) (s₂ := Y)) g
      (gridMul r.base ⟨_,rowsMass r hm hy ok⟩)
    have sub : (W ∪ Y) \ Y = W := by
      ext n
      simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨a,b⟩ => a.resolve_right b, fun h => ⟨Or.inl h, disjoint_left.mp hd h⟩⟩
    rw [sub] at gg
    exact ⟨gg, ok⟩
  · rintro ⟨g,ok⟩
    exact gridUnion hd g (gridMul r.base ⟨_,rowsMass r hm hy ok⟩)

#print axioms rowMass
#print axioms rowNecessary
#print axioms rowsMass
#print axioms gridRows
end Gap287.G40
