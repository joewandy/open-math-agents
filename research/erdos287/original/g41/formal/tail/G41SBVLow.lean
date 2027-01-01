import G41SBVResidue
import BombieriVinogradov.Assembly.VaughanMeanValue.TypeIOne

/-! The existing small-modulus product estimate also supplies all small
primitive conductors, even when the complete modulus is much larger. -/
noncomputable section
namespace Gap287.G41.SBV
open Finset Real BombieriVinogradov.VaughanMeanValue BombieriVinogradov.LargeSieve
open scoped Classical
set_option maxHeartbeats 2500000

variable {X d r R : ℕ} {f : ℕ → ℝ} {E : ℕ → ℝ}

private theorem exactResidues [NeZero d] (X : ℕ) (f : ℕ → ℝ)
    (χ : DirichletCharacter ℂ d) :
    (∑ n ∈ Icc 1 X, (f n:ℂ)*χ (n:ZMod d)) =
      ∑ y : ZMod d, (residue X f d y.val:ℂ)*χ y := by
  simp only [residue,sum_filter,Complex.ofReal_sum,sum_mul]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_eq_single (n:ZMod d)]
  · have e := (ZMod.natCast_eq_natCast_iff n (n:ZMod d).val d).mp
      (ZMod.natCast_zmod_val (n:ZMod d)).symm
    rw [if_pos e]
  · intro y _ h
    have e : ¬n ≡ y.val [MOD d] := fun z => h
      (((ZMod.natCast_eq_natCast_iff n y.val d).mpr z).trans
        (ZMod.natCast_zmod_val y)).symm
    rw [if_neg e]
    simp
  · exact fun h => (h (mem_univ _)).elim

private theorem untwistedBound [NeZero d] (χ : DirichletCharacter ℂ d) (ne : χ ≠ 1)
    (e : 0 ≤ E d ∧ ∀ t : ℕ, t.Coprime d →
      |residue X f d t - mass X f/(d.totient:ℝ)| ≤ E d) :
    ‖∑ n ∈ Icc 1 X, (f n:ℂ)*χ (n:ZMod d)‖ ≤ (d:ℝ)*E d := by
  let c := mass X f/(d.totient:ℝ)
  have z : (∑ y : ZMod d, (residue X f d y.val:ℂ)*χ y) =
      ∑ y : ZMod d, ((residue X f d y.val - c:ℝ):ℂ)*χ y := by
    simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib,← mul_sum,MulChar.sum_eq_zero_of_ne_one ne,
      mul_zero,sub_zero]
  rw [exactResidues,z]
  apply (norm_sum_le ..).trans
  have card : ∑ _ : ZMod d, E d = (d:ℝ)*E d := by
    rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [← card]
  refine sum_le_sum fun y _ => ?_
  by_cases h : IsUnit y
  · have t : y.val.Coprime d := (ZMod.isUnit_iff_coprime _ _).mp (by
      rwa [ZMod.natCast_zmod_val])
    rw [norm_mul]
    apply (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact e.2 _ t
  rw [χ.map_nonunit h,mul_zero,norm_zero]
  exact e.1

private theorem maskedBound (X : ℕ) (hf : ∀ n, 0 ≤ f n) (r : ℕ)
    (χ : DirichletCharacter ℂ d) :
    ‖twist X f r χ‖ ≤ ‖∑ n ∈ Icc 1 X, (f n:ℂ)*χ (n:ZMod d)‖ + missing X f r := by
  let s := fun n : ℕ => (f n:ℂ)*χ (n:ZMod d)
  have e : twist X f r χ =
      ∑ n ∈ Icc 1 X, s n - ∑ n ∈ Icc 1 X with ¬n.Coprime r, s n := by
    rw [← sum_filter_add_sum_filter_not (Icc 1 X) (fun n => n.Coprime r) s,add_sub_cancel_right]
    rw [sum_filter]
    rfl
  rw [e]
  apply (norm_sub_le ..).trans
  apply add_le_add_right
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun n _ => ?_
  dsimp only [s]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf n)]
  exact mul_le_of_le_one_right (hf n) (χ.norm_le_one _)

theorem lowRow (r : ℕ) (dp : 0 < d) (hf : ∀ n, 0 ≤ f n)
    (e : 0 ≤ E d ∧ ∀ t : ℕ, t.Coprime d →
      |residue X f d t - mass X f/(d.totient:ℝ)| ≤ E d) :
    prim X f r d / (d.totient:ℝ) ≤ (d:ℝ)*E d + missing X f r := by
  let : NeZero d := ⟨dp.ne'⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr dp)),mul_comm]
  apply (sum_le_sum (s := (primitiveCharacters d).erase 1) (fun χ hχ =>
    (maskedBound X hf r χ).trans
      (add_le_add_left (untwistedBound χ (mem_erase.mp hχ).1 e) (missing X f r)))).trans
  rw [sum_const,nsmul_eq_mul]
  have card := (card_le_card (erase_subset 1 (primitiveCharacters d))).trans
    (primitiveCharacters_card_le_totient d)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) e.1) (missingNonneg hf _ _))

theorem low (r R : ℕ) (hf : ∀ n, 0 ≤ f n)
    (e : ∀ d ∈ Icc 1 R, 0 ≤ E d ∧ ∀ t : ℕ, t.Coprime d →
      |residue X f d t - mass X f/(d.totient:ℝ)| ≤ E d) :
    ∑ d ∈ Icc 1 R, prim X f r d / (d.totient:ℝ) ≤
      R * (∑ d ∈ Icc 1 R, E d) + R * missing X f r := by
  have row (d) (hd : d ∈ Icc 1 R) := (lowRow r (mem_Icc.mp hd).1 hf (e d hd)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp hd).2) (e d hd).1)
      (missing X f r))
  refine (sum_le_sum row).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  simp

#print axioms low
end Gap287.G41.SBV
