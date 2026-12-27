import Dimensions

/-!
The outer row primes may exceed p. Adapt the row agreement proof of
g23/rectlean/Rectangle to use only r ≠ p. The original counting,
intersection, column agreement and energy estimates still apply.
-/

noncomputable section
namespace Gap287.G23.Outer

open Finset Real Rect Gap287.G22.Concentration
open scoped Classical

structure ArrayData (p : ℕ) (R T : ℝ) (A B : Finset ℕ) : Prop where
  rows : ∀ r ∈ A, r.Prime ∧ (r:ℝ) ≤ R ∧ r ≠ p
  cols : ∀ s ∈ B, s.Prime ∧ (s:ℝ) ≤ T ∧ s < p
  supply : ∀ G ⊆ A, 3*#A < 4*#G → p*R < ((∏ r ∈ G, r : ℕ) : ℝ)
  overlap : ∀ J ⊆ B, #B < 2*#J → R ≤ ((∏ s ∈ J, s : ℕ) : ℝ)

variable {p r s : ℕ} {R T : ℝ} {A B : Finset ℕ} {D : Finset (ℕ × ℕ)}
    [Fact p.Prime] {h : ZMod p}

theorem product_center (pr : r.Prime) (nr : r ≠ p) (ps : s.Prime) (sp : s < p) :
    (((r:ℤ)*s*center p 1 h r s:ℤ):ZMod p) = h := by
  have pp : p.Prime := Fact.out
  have unit : ((r*s:ℕ):ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp pr,
      Nat.prime_dvd_prime_iff_eq pp ps]
    exact not_or.mpr ⟨nr.symm,sp.ne'⟩
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,center,
    ZMod.coe_valMinAbs,one_mul,← Nat.cast_mul,mul_div_cancel₀ _ unit]

/-- All the quiet cells in a nonempty row give one integer. -/
theorem ArrayData.row (rect : ArrayData p R T A B) (ra : r ∈ A) (nz : h ≠ 0)
    (ne : (quietCols B (quiet p T (center p 1 h)) r).Nonempty) :
    ∃ x : ℤ, (x:ZMod p) = h ∧ (x:ZMod p) ≠ 0 ∧ (r:ℤ) ∣ x ∧
      2*(x.natAbs:ℝ) < p*R ∧
      ∀ s ∈ quietCols B (quiet p T (center p 1 h)) r, (s:ℤ) ∣ x := by
  let Q := quietCols B (quiet p T (center p 1 h)) r
  obtain ⟨prime, bound, diff⟩ := rect.rows r ra
  have pp : p.Prime := Fact.out
  have get (s : ℕ) (hs : s ∈ Q) :
      ∃ x : ℤ, (x:ZMod p) = h ∧ (x:ZMod p) ≠ 0 ∧ (r:ℤ) ∣ x ∧
        2*x.natAbs < p*r ∧ (s:ℤ) ∣ x := by
    obtain ⟨sb, low⟩ := mem_filter.mp hs
    have res := product_center (h := h) prime diff (rect.cols s sb).1 (rect.cols s sb).2.2
    refine ⟨(r:ℤ)*s*center p 1 h r s, res, res.trans_ne nz,
      dvd_mul_of_dvd_left (dvd_mul_right _ _) _, ?_, dvd_mul_of_dvd_left (dvd_mul_left _ _) _⟩
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    let b := (center p 1 h r s).natAbs
    have e : 2*(s:ℝ)*b < p := by
      apply lt_of_le_of_lt _ low
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rect.cols s sb).2.1 (by norm_num)) (by positivity)
    have si : 2*s*b < p := by exact_mod_cast e
    change 2*(r*s*b) < p*r
    exact lt_of_eq_of_lt (by ring) (Nat.mul_lt_mul_of_pos_right si prime.pos)
  obtain ⟨s, hs⟩ := ne
  obtain ⟨x, xh, xn, rx, sx, _⟩ := get s hs
  have cp := (Nat.coprime_primes pp prime).mpr diff.symm
  refine ⟨x, xh, xn, rx, ?_, ?_⟩
  · have h' : 2*(x.natAbs:ℝ) < (p:ℝ)*r := by exact_mod_cast sx
    exact h'.trans_le (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg p))
  · intro i hi
    obtain ⟨y, yh, _, ry, sy, iy⟩ := get i hi
    have eq := (ZMod.intCast_eq_intCast_iff x y p).mp (xh.trans yh.symm)
    rwa [agree cp rx ry eq sx sy]

/-- At least one sixteenth of all centered lifts are nonquiet. -/
theorem ArrayData.nonquiet (rect : ArrayData p R T A B) (nz : h ≠ 0) :
    #A * #B ≤ 16*#(outside A B (quiet p T (center p 1 h))) := by
  by_contra! few
  let Q := quietCols B (quiet p T (center p 1 h))
  obtain ⟨G, sub, many, high, overlap⟩ := overlap_of_few few
  have data (r) (rg : r ∈ G) := rect.row (sub rg) nz
    (card_pos.mp (by have := high r rg; omega))
  obtain ⟨r, rg⟩ := (show G.Nonempty from card_pos.mp (by omega))
  obtain ⟨x, xh, xn, _, sx, dx⟩ := data r rg
  have common (i) (ig : i ∈ G) : i ∣ x.natAbs := by
    obtain ⟨y, yh, _, iy, sy, dy⟩ := data i ig
    let J := Q r ∩ Q i
    have inside : J ⊆ B := inter_subset_left.trans (filter_subset _ _)
    have cols (s) (hs : s ∈ J) : Nat.Prime s ∧ s < p := by
      exact ⟨(rect.cols s (inside hs)).1,(rect.cols s (inside hs)).2.2⟩
    have eq := agree_columns cols (rect.overlap J inside (overlap r rg i ig))
      (xh.trans yh.symm) sx sy (fun s hs => dx s (mem_inter.mp hs).1)
      (fun s hs => dy s (mem_inter.mp hs).2)
    rw [eq]
    exact Int.natCast_dvd.mp iy
  have div := prod_primes_dvd x.natAbs (fun i hi => (rect.rows i (sub hi)).1.prime) common
  have px : 0 < x.natAbs := Int.natAbs_pos.mpr (by rintro rfl; simp at xn)
  have le : ((∏ r ∈ G, r : ℕ) : ℝ) ≤ x.natAbs := by exact_mod_cast Nat.le_of_dvd px div
  linarith only [rect.supply G sub many, sx, le, Nat.cast_nonneg (α := ℝ) x.natAbs]

/-- The exact real estimate, for any deletion set of cardinality at
most one thirty-second of the rectangle. -/
theorem ArrayData.energy (rect : ArrayData p R T A B) (tp : 0 < T)
    (nz : h ≠ 0) (erase : 32*#D ≤ #A * #B) :
    (#A:ℝ) * #B / (128*T^2) ≤ energy p (center p 1 h) ((A ×ˢ B) \ D) :=
  energy_bound (Fact.out : p.Prime).pos tp (rect.nonquiet nz) erase

#print axioms product_center
#print axioms ArrayData.row
#print axioms ArrayData.nonquiet
#print axioms ArrayData.energy
end Gap287.G23.Outer
end
