import G41ClassicalBudget
import G41ClassicalResidue

/-! Pay all auxiliary moduli in a dyadic interval, including the
nonzero determinants. The exponent test for that loss is separate. -/
noncomputable section
namespace Gap287.G41.Smooth
open Finset Erdos287 Erdos287.PairPrimeMoment Gap287.Signed
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
attribute [local irreducible] DICutoff.order

variable {R H : Finset ℕ} {A : ℤ} {r h d : ℕ} {K M N ε X U D C F : ℝ}
  {qs : Finset ℕ+}

def auxScale (B f : ℕ+) (d : ℕ) := (B:ℝ) * (f:ℝ) * d

def dyadic (d : ℕ) (qs : Finset ℕ+) : Prop :=
  ∀ q ∈ qs, d ≤ (q:ℕ) ∧ (q:ℕ) < 2*d

theorem dyadic.card (hd : dyadic d qs) : (qs.card:ℝ) ≤ d := by
  have c : qs.card ≤ (Ico d (2*d)).card := by
    apply card_le_card_of_injOn (fun q : ℕ+ => (q:ℕ))
    · exact fun q hq => mem_Ico.mpr (hd q hq)
    exact fun _ _ _ _ e => Subtype.ext e
  rw [Nat.card_Ico] at c
  exact_mod_cast (show qs.card ≤ d by omega)

theorem dyadic.mem (hd : dyadic d qs) (B f : ℕ+) {q : ℕ+} (hq : q ∈ qs) :
    B*f*q ∈ posWin (auxScale B f d) := by
  obtain ⟨l,v⟩ := hd _ hq
  apply mem_subtype.mpr
  apply win_of (B*f*q).pos
  · simp only [auxScale,PNat.mul_coe,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast l) (by positivity)
  · simp only [auxScale,PNat.mul_coe,Nat.cast_mul]
    have z : (q:ℝ) ≤ 2 * d := by exact_mod_cast v.le
    exact (mul_le_mul_of_nonneg_left z (by positivity :
      (0:ℝ) ≤ (B:ℝ)*(f:ℝ))).trans_eq (by ring)

theorem nonnegative (b : Box R H A r h K) (g : Guard r h A ε X U D C F) (M : ℝ) :
    0 ≤ budget r h A K M ε X U D C F := by
  have k := zero_lt_one.trans_le b.cap
  have c := zero_lt_one.trans_le g.base.c
  have d := zero_lt_one.trans_le g.base.d
  have x := zero_lt_one.trans_le g.base.cap
  unfold budget diagonalCost oneCost endTerms ordinaryCap
  positivity

/-- f is the fixed modulus, B the positive root denominator, d the
auxiliary scale. The inner modulus is B*f*q. All q are paid even off
diagonal. The single factor f*q counts the classes for each cell. -/
theorem weighted (b : Box R H A r h K) (hd : dyadic d qs) (B f : ℕ+)
    (S : ℕ+ → Finset Cell) (a : ℕ+ → Row → ℂ)
    (z : (q : ℕ+) → Cell → ZMod ((f:ℕ)*(q:ℕ)) → ℂ)
    (ha : ∀ q ∈ qs, ∀ t ∈ R ×ˢ H, ‖a q t‖ ≤ M)
    (hz : ∀ q ∈ qs, ∀ p ∈ S q, ∀ j, ‖z q p j‖ ≤ N)
    (g : Guard r h A ε X (auxScale B f d) D C F)
    (inside : ∀ q ∈ qs, Inside D C (S q)) :
    ‖∑ q ∈ qs, first R H A (B*f*q) (S q) (quotient ((f:ℕ)*(q:ℕ))) (a q) (z q)‖ ^ 2 ≤
      (d:ℝ)^2 * (42*C*D) * ((f:ℝ)*(2*d)) * N^2 *
        budget r h A K M ε X (auxScale B f d) D C F := by
  let price₀ := budget r h A K M ε X (auxScale B f d) D C F
  have bp : 0 ≤ price₀ := nonnegative b g M
  have c := zero_lt_one.trans_le g.base.c
  have dp := zero_lt_one.trans_le g.base.d
  let bound := (42*C*D) * ((f:ℝ)*(2*d)) * N^2 * price₀
  let term₀ := fun q : ℕ+ => first R H A (B*f*q) (S q) (quotient ((f:ℕ)*(q:ℕ))) (a q) (z q)
  have mx (q : ℕ+) (hq : q ∈ qs) : ‖term₀ q‖^2 ≤ bound := by
    have sc : ((S q).card:ℝ) ≤ 42*C*D :=
      (Nat.cast_le.mpr (card_le_card ((inside q hq).sub dp c))).trans
        (cells_card g.base.d g.base.c)
    have qf : (((f:ℕ)*(q:ℕ):ℕ):ℝ) ≤ (f:ℝ)*(2*d) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hd q hq).2.le) (Nat.cast_nonneg _)
    have v := quotient_bound b (a q) (z q) (ha q hq) (hz q hq)
      (hd.mem B f hq) g (inside q hq)
    exact v.trans (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul sc qf (Nat.cast_nonneg _) (by positivity)) (sq_nonneg _))
      (total_le b.pos g)
      ((norm_nonneg _).trans (paired_bound b (quotient ((f:ℕ)*(q:ℕ))) (a q)
        (ha q hq) (hd.mem B f hq) g)) (by positivity))
  have nn : 0 ≤ bound := by unfold bound; positivity
  calc
    _ ≤ (∑ q ∈ qs, ‖term₀ q‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (qs.card:ℝ) * ∑ q ∈ qs, ‖term₀ q‖^2 :=
      sq_sum_le_card_mul_sum_sq (s := qs) (f := fun q => ‖term₀ q‖)
    _ ≤ (qs.card:ℝ) * ∑ _q ∈ qs, bound :=
      mul_le_mul_of_nonneg_left (sum_le_sum mx) (Nat.cast_nonneg _)
    _ = (qs.card:ℝ)^2 * bound := by rw [sum_const,nsmul_eq_mul,sq,mul_assoc]
    _ ≤ (d:ℝ)^2 * bound :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hd.card 2) nn
    _ = _ := by unfold bound price₀; ring

theorem corrected_family (b : Box R H A r h K) (hd : dyadic d qs) (B f : ℕ+)
    (S : ℕ+ → Finset Cell) (a : ℕ+ → Row → ℂ) (z : ℕ+ → Cell → ℂ)
    (aux : ℕ+ → ℤ) (a₀ : ℤ)
    (ha : ∀ q ∈ qs, ∀ t ∈ R ×ˢ H, ‖a q t‖ ≤ M)
    (hz : ∀ q ∈ qs, ∀ p ∈ S q, ‖z q p‖ ≤ N)
    (g : Guard r h A ε X (auxScale B f d) D C F)
    (inside : ∀ q ∈ qs, Inside D C (S q)) :
    ‖∑ q ∈ qs, corrected R H A (B*f*q) (S q) f q (aux q) a₀ (a q) (z q)‖ ^ 2 ≤
      (d:ℝ)^2 * (42*C*D) * ((f:ℝ)*(2*d)) * N^2 *
        budget r h A K M ε X (auxScale B f d) D C F := by
  have dvd (q : ℕ+) : (f:ℕ)*(q:ℕ) ∣ ((B*f*q:ℕ+):ℕ) := by
    rw [PNat.mul_coe,PNat.mul_coe,mul_assoc]
    exact dvd_mul_left _ _
  simp_rw [corrected_eq (dvd _)]
  apply weighted b hd B f S a _ ha _ g inside
  intro q hq p hp j
  rw [external,norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fromClass_norm _ _ _ _)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (fromClass_norm _ _ _ _)).trans (hz q hq p hp))

#print axioms dyadic.card
#print axioms dyadic.mem
#print axioms weighted
#print axioms corrected_family
end Gap287.G41.Smooth
end
