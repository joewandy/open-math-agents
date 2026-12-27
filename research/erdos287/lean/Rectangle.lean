import RectangleCount

/-!
The arithmetic overlap argument for the rectangular cofactors.
The row and column cutoffs are real, so the quietness test uses the
same T as the estimate in the paper. The representatives are actual
centered lifts from the prime field.
-/

open Finset Gap287.G22.Concentration
open scoped Classical
namespace Gap287.G23.Rect

/-- The rows and columns are sets of distinct primes. Product size
conditions apply only to the strict fractions obtained by counting. -/
structure Rectangle (p a : ℕ) (R T : ℝ) (A B : Finset ℕ) : Prop where
  rows : ∀ r ∈ A, r.Prime ∧ (r:ℝ) ≤ R
  cols : ∀ s ∈ B, s.Prime ∧ (s:ℝ) ≤ T
  small : ∀ r ∈ A, ∀ s ∈ B, 0 < a*r*s ∧ a*r*s < p
  supply : ∀ G ⊆ A, 3*#A < 4*#G → p*R < ((∏ r ∈ G, r : ℕ) : ℝ)
  overlap : ∀ J ⊆ B, #B < 2*#J → R ≤ ((∏ s ∈ J, s : ℕ) : ℝ)

variable {p a r s : ℕ} {R T : ℝ} {A B : Finset ℕ} {D : Finset (ℕ × ℕ)}

noncomputable def center (p a : ℕ) [Fact p.Prime] (h : ZMod p) (r s : ℕ) : ℤ :=
  (h / ((a*r*s : ℕ) : ZMod p)).valMinAbs

variable [Fact p.Prime] {h : ZMod p}

private theorem small_cast {j : ℕ} (hj : 0 < j ∧ j < p) : (j:ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun dv => hj.2.not_ge (Nat.le_of_dvd hj.1 dv)

/-- Multiplying by r and s leaves the same nonzero residue h/a. -/
theorem center_residue (small : 0 < a*r*s ∧ a*r*s < p) (nz : h ≠ 0) :
    (((r:ℤ)*s*center p a h r s : ℤ) : ZMod p) = h/(a:ZMod p) ∧
      h/(a:ZMod p) ≠ 0 := by
  have ne := small_cast small
  have na : (a:ZMod p) ≠ 0 := by
    intro eq
    apply ne
    rw [Nat.cast_mul, Nat.cast_mul, eq, zero_mul, zero_mul]
  refine ⟨(eq_div_iff na).mpr ?_, div_ne_zero nz na⟩
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, center,
    ZMod.coe_valMinAbs]
  calc
    _ = (h / ((a*r*s : ℕ) : ZMod p)) * ((a*r*s : ℕ) : ZMod p) := by
      push_cast
      ring
    _ = h := div_mul_cancel₀ _ ne

/-- All the quiet cells in a nonempty row give one integer. -/
theorem Rectangle.row (rect : Rectangle p a R T A B) (ra : r ∈ A) (nz : h ≠ 0)
    (ne : (quietCols B (quiet p T (center p a h)) r).Nonempty) :
    ∃ x : ℤ, (x:ZMod p) = h/(a:ZMod p) ∧ (x:ZMod p) ≠ 0 ∧ (r:ℤ) ∣ x ∧
      2*(x.natAbs:ℝ) < p*R ∧
      ∀ s ∈ quietCols B (quiet p T (center p a h)) r, (s:ℤ) ∣ x := by
  let Q := quietCols B (quiet p T (center p a h)) r
  obtain ⟨prime, bound⟩ := rect.rows r ra
  have pp : p.Prime := Fact.out
  have get (s : ℕ) (hs : s ∈ Q) :
      ∃ x : ℤ, (x:ZMod p) = h/(a:ZMod p) ∧ (x:ZMod p) ≠ 0 ∧ (r:ℤ) ∣ x ∧
        2*x.natAbs < p*r ∧ (s:ℤ) ∣ x := by
    obtain ⟨sb, low⟩ := mem_filter.mp hs
    obtain ⟨res, nres⟩ := center_residue (rect.small r ra s sb) nz
    refine ⟨(r:ℤ)*s*center p a h r s, res, res.trans_ne nres,
      dvd_mul_of_dvd_left (dvd_mul_right _ _) _, ?_, dvd_mul_of_dvd_left (dvd_mul_left _ _) _⟩
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    let b := (center p a h r s).natAbs
    have e : 2*(s:ℝ)*b < p := by
      apply lt_of_le_of_lt _ low
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rect.cols s sb).2 (by norm_num)) (by positivity)
    have si : 2*s*b < p := by exact_mod_cast e
    change 2*(r*s*b) < p*r
    exact lt_of_eq_of_lt (by ring) (Nat.mul_lt_mul_of_pos_right si prime.pos)
  obtain ⟨s, hs⟩ := ne
  obtain ⟨x, xh, xn, rx, sx, _⟩ := get s hs
  have smaller := rect.small r ra s (mem_filter.mp hs).1
  have rp := (Nat.le_of_dvd smaller.1 (dvd_mul_of_dvd_left (dvd_mul_left r a) s)).trans_lt
    smaller.2
  have cp := (Nat.coprime_primes pp prime).mpr rp.ne'
  refine ⟨x, xh, xn, rx, ?_, ?_⟩
  · have h' : 2*(x.natAbs:ℝ) < (p:ℝ)*r := by exact_mod_cast sx
    exact h'.trans_le (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg p))
  · intro i hi
    obtain ⟨y, yh, _, ry, sy, iy⟩ := get i hi
    have eq := (ZMod.intCast_eq_intCast_iff x y p).mp (xh.trans yh.symm)
    rwa [agree cp rx ry eq sx sy]

/-- Agreement modulo p and divisibility by the common column primes force
two representatives of magnitude below pR/2 to agree as integers. -/
theorem agree_columns {J : Finset ℕ} {x y : ℤ}
    (primes : ∀ s ∈ J, Nat.Prime s ∧ s < p)
    (large : R ≤ ((∏ s ∈ J, s : ℕ) : ℝ))
    (same : (x:ZMod p) = y) (sx : 2*(x.natAbs:ℝ) < p*R) (sy : 2*(y.natAbs:ℝ) < p*R)
    (dx : ∀ s ∈ J, (s:ℤ) ∣ x) (dy : ∀ s ∈ J, (s:ℤ) ∣ y) : x = y := by
  let d := ∏ s ∈ J, s
  have cp : p.Coprime d := Nat.Coprime.prod_right fun s hs =>
    (Nat.coprime_primes Fact.out (primes s hs).1).mpr (primes s hs).2.ne'
  have dv (z : ℤ) (div : ∀ s ∈ J, (s:ℤ) ∣ z) : (d:ℤ) ∣ z :=
    Int.natCast_dvd.mpr (prod_primes_dvd _ (fun i hi => (primes i hi).1.prime)
      fun i hi => Int.natCast_dvd.mp (div i hi))
  have upper : p*R ≤ (p:ℝ)*d := mul_le_mul_of_nonneg_left large (Nat.cast_nonneg p)
  exact agree cp (dv x dx) (dv y dy) ((ZMod.intCast_eq_intCast_iff x y p).mp same)
    (by exact_mod_cast sx.trans_le upper) (by exact_mod_cast sy.trans_le upper)

/-- At least one sixteenth of all centered lifts are nonquiet. -/
theorem Rectangle.nonquiet (rect : Rectangle p a R T A B) (nz : h ≠ 0) :
    #A * #B ≤ 16*#(outside A B (quiet p T (center p a h))) := by
  by_contra! few
  let Q := quietCols B (quiet p T (center p a h))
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
      have sm := rect.small r (sub rg) s (inside hs)
      exact ⟨(rect.cols s (inside hs)).1,
        (Nat.le_of_dvd sm.1 (dvd_mul_left _ _)).trans_lt sm.2⟩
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
theorem Rectangle.energy (rect : Rectangle p a R T A B) (tp : 0 < T)
    (nz : h ≠ 0) (erase : 32*#D ≤ #A * #B) :
    (#A:ℝ) * #B / (128*T^2) ≤ energy p (center p a h) ((A ×ˢ B) \ D) :=
  energy_bound (Fact.out : p.Prime).pos tp (rect.nonquiet nz) erase

#print axioms center_residue
#print axioms Rectangle.row
#print axioms agree_columns
#print axioms Rectangle.nonquiet
#print axioms Rectangle.energy
end Gap287.G23.Rect
