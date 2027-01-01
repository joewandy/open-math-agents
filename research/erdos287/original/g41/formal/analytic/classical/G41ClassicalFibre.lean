import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Zero
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.FibreCount.Large

/-! Type I with one quotient class. A signed frequency block is handled
by positive indices and a signed A. No restriction that the class be a unit.
Merge the class sum before estimating the absolute values of the coefficients. -/

noncomputable section
namespace Gap287.G41.Smooth
open Finset Erdos287.PairPrimeMoment
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev Row := ℕ × ℕ
abbrev Pair := TypeIFirstPair
abbrev Key := ℕ × ℤ
abbrev rect (R H : Finset ℕ) := (R ×ˢ H) ×ˢ (R ×ˢ H)
abbrev key (A : ℤ) := typeIFirstNativeKey 1 A

structure Box (R H : Finset ℕ) (A : ℤ) (r h : ℕ) (K : ℝ) : Prop where
  nz : A ≠ 0
  pos : 0 < r
  short : h ≤ r
  rows : R ⊆ Ico r (2*r)
  freq : H ⊆ Ioc 0 h
  cap : 1 ≤ K
  divR : ∀ i ∈ R, (i.divisors.card : ℝ) ≤ K
  divV : ∀ i ∈ R, ∀ j ∈ R, ((i*j).divisors.card : ℝ) ≤ K
  divRH : ∀ i ∈ R, ∀ j ∈ H, ((i*j).divisors.card : ℝ) ≤ K

variable {R H : Finset ℕ} {A : ℤ} {r h : ℕ} {K M : ℝ} {J : Type}

theorem Box.row_pos (b : Box R H A r h K) (i : ℕ) (hi : i ∈ R) : 0 < i :=
  b.pos.trans_le (mem_Ico.mp (b.rows hi)).1

theorem Box.cardR (b : Box R H A r h K) : (R.card : ℝ) ≤ r := by
  exact_mod_cast (card_le_card b.rows).trans (show (Ico r (2*r)).card ≤ r by
    rw [Nat.card_Ico]; omega)

theorem Box.cardH (b : Box R H A r h K) : (H.card : ℝ) ≤ h := by
  exact_mod_cast (card_le_card b.freq).trans (show (Ioc 0 h).card ≤ h by
    rw [Nat.card_Ioc]; omega)

/-- The zero determinant is charged in l¹ for every q. -/
theorem Box.diagonal (b : Box R H A r h K) :
    ((typeIFirstDiagonal (rect R H) A).card : ℝ) ≤ r * (h : ℝ) * K := by
  rw [typeIFirstDiagonal_card_eq R H A b.nz, Nat.cast_sum]
  simp_rw [Nat.cast_sum]
  have hK := zero_le_one.trans b.cap
  exact (typeIDiagonal_count_le R H b.row_pos (fun _ hi => (mem_Ioc.mp (b.freq hi)).1)
    b.divRH).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul b.cardR b.cardH (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hK)

theorem Box.gcd_sum (b : Box R H A r h K) :
    (∑ i ∈ R, ∑ j ∈ R, (i.gcd j : ℝ) / i) ≤ 2 * K * r := by
  have rp : (0 : ℝ) < r := by exact_mod_cast b.pos
  have hK := zero_le_one.trans b.cap
  have a := typeIFirst_sum_gcd_quotient_le R (2*r) r K rp
    (fun i hi => ⟨b.row_pos i hi, by exact_mod_cast (mem_Ico.mp (b.rows hi)).1,
      (mem_Ico.mp (b.rows hi)).2.le⟩) b.divR
  refine a.trans ?_
  push_cast
  rw [div_le_iff₀ rp]
  calc
    _ ≤ (r : ℝ) * (2 * r) * K := by gcongr; exact_mod_cast b.cardR
    _ = _ := by ring

/-- The full rectangular energy bounds any subfamily, so one need not
count the allowed moduli dividing each determinant. -/
theorem Box.fibre (b : Box R H A r h K) :
    (typeIFirstFibreEnergy (rect R H) 1 A : ℝ) ≤ 3 * K^2 * (r : ℝ)^2 * (h : ℝ)^2 := by
  have hK := zero_le_one.trans b.cap
  have hS : ∀ p ∈ rect R H, 0 < p.1.1 ∧ 0 < p.2.1 ∧ p.1.2 ∈ H ∧ p.2.2 ∈ H := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    obtain ⟨l,u⟩ := mem_product.mp h₁
    obtain ⟨v,w⟩ := mem_product.mp h₂
    exact ⟨b.row_pos _ l, b.row_pos _ v, u, w⟩
  have dv : ∀ p ∈ rect R H, ((typeIFirstNativeModulus 1 p).divisors.card : ℝ) ≤ K := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    simpa [typeIFirstNativeModulus] using
      b.divV _ (mem_product.mp h₁).1 _ (mem_product.mp h₂).1
  have t := typeIFirstFibreEnergy_weighted_le (rect R H) H 0 h (by simpa using b.freq)
    1 (by decide) A b.nz K hK hS dv
  have cap : (R.card : ℝ) * R.card ≤ K * (r : ℝ)^2 := by
    apply le_trans (b := (r : ℝ)^2)
    · rw [sq]
      exact mul_le_mul b.cardR b.cardR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact le_mul_of_one_le_left (sq_nonneg _) b.cap
  have hr : (h : ℝ) ≤ r := by exact_mod_cast b.short
  have g := mul_le_mul hr b.gcd_sum (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have num : (∑ i ∈ R, ∑ j ∈ R, (1 + (h : ℝ) * i.gcd j / i)) ≤ 3 * K * (r : ℝ)^2 := by
    simp_rw [mul_div_assoc, sum_add_distrib, ← mul_sum]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    linarith only [cap,g]
  refine t.trans ?_
  rw [typeIFirstRectangle_sum R H (fun i j => 1 + (h : ℝ) * i.gcd j / i)]
  calc
    _ ≤ K * ((h : ℝ)^2 * (3 * K * (r : ℝ)^2)) := by
      apply mul_le_mul_of_nonneg_left _ hK
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) b.cardH 2) num
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) (sq_nonneg _)
    _ = _ := by ring

def pairWeight (label : Row → J) (a : Row → ℂ) (p : Pair) : ℂ :=
  if label p.1 = label p.2 then a p.1 * star (a p.2) else 0

def merged (S : Finset Pair) (A : ℤ) (label : Row → J) (a : Row → ℂ) (k : Key) : ℂ :=
  ∑ p ∈ typeIFirstSubfibre S 1 A k, pairWeight label a p

def energyCap (K M : ℝ) (r h : ℕ) := 3 * M^4 * K^2 * (r : ℝ)^2 * (h : ℝ)^2

theorem norm_pair (label : Row → J) (a : Row → ℂ) (ha : ∀ t ∈ R ×ˢ H, ‖a t‖ ≤ M)
    (p : Pair) (hp : p ∈ rect R H) : ‖pairWeight label a p‖ ≤ M^2 := by
  unfold pairWeight
  split
  · rw [norm_mul, norm_star, sq]
    obtain ⟨l,u⟩ := mem_product.mp hp
    exact mul_le_mul (ha _ l) (ha _ u) (norm_nonneg _) ((norm_nonneg _).trans (ha _ l))
  simpa using sq_nonneg M

theorem norm_merged (label : Row → J) (a : Row → ℂ) (ha : ∀ t ∈ R ×ˢ H, ‖a t‖ ≤ M)
    (k : Key) :
    ‖merged (rect R H) A label a k‖ ≤
      ((typeIFirstSubfibre (rect R H) 1 A k).card : ℝ) * M^2 := by
  apply (norm_sum_le _ _).trans
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := typeIFirstSubfibre (rect R H) 1 A k)
      (fun p hp => norm_pair label a ha p (mem_filter.mp hp).1))

theorem merged_zero (S : Finset Pair) (label : Row → J) (a : Row → ℂ) (k : Key)
    (hk : k ∉ S.image (key A)) : merged S A label a k = 0 := by
  apply sum_eq_zero
  intro p hp
  exact (hk (mem_image.mpr ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)).elim

theorem merged_energy (b : Box R H A r h K) (label : Row → J) (a : Row → ℂ)
    (ha : ∀ t ∈ R ×ˢ H, ‖a t‖ ≤ M) (E : Finset Key) :
    ∑ k ∈ E, ‖merged (rect R H) A label a k‖ ^ 2 ≤ energyCap K M r h := by
  let S := rect R H
  let T := S.image (key A)
  have hs : ∑ k ∈ E, ‖merged S A label a k‖ ^ 2 ≤
      ∑ k ∈ T, ‖merged S A label a k‖ ^ 2 := by
    calc
      _ = ∑ k ∈ E ∩ T, ‖merged S A label a k‖ ^ 2 := by
        symm
        apply sum_subset inter_subset_left
        intro k hk hkt
        have hn : k ∉ T := fun e => hkt (mem_inter.mpr ⟨hk,e⟩)
        rw [merged_zero S label a k hn]
        norm_num
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _)
  refine hs.trans ?_
  calc
    _ ≤ ∑ k ∈ T, ((typeIFirstSubfibre S 1 A k).card : ℝ)^2 * M^4 := by
      apply sum_le_sum
      intro k _
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_merged (A := A) label a ha k) 2).trans ?_
      unfold S
      exact le_of_eq (by ring)
    _ = (typeIFirstFibreEnergy S 1 A : ℝ) * M^4 := by
      rw [← sum_mul, typeIFirstFibreEnergy, Nat.cast_sum]
      simp only [Nat.cast_pow, T, key]
    _ ≤ (3 * K^2 * (r : ℝ)^2 * (h : ℝ)^2) * M^4 :=
      mul_le_mul_of_nonneg_right b.fibre (by positivity)
    _ = energyCap K M r h := by unfold energyCap; ring

#print axioms Box.diagonal
#print axioms Box.fibre
#print axioms merged_energy
end Gap287.G41.Smooth
end
