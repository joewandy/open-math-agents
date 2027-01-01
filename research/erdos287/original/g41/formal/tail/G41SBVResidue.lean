import G41SBVBlocks
import BombieriVinogradov.Helpers.DirichletCharacter.FiniteResidueNormBound
import BombieriVinogradov.Helpers.DirichletCharacter.ConductorSumReindex
import BombieriVinogradov.Helpers.DirichletCharacter.PrimitiveDifference
import BombieriVinogradov.Helpers.Nat.DivisorSumComparison
import BombieriVinogradov.Helpers.RealAnalysis.TotientProductWeight
import BombieriVinogradov.Proof.WeightedBombieriVinogradov.CharacterReduction.Mean

noncomputable section
namespace Gap287.G41.SBV
open Finset Real BombieriVinogradov.LargeSieve
open scoped Classical
set_option maxHeartbeats 2500000

/-- Ordinary progression and unrestricted masses, both through X. -/
def residue (X : ℕ) (f : ℕ → ℝ) (q t : ℕ) :=
  ∑ n ∈ Icc 1 X with n ≡ t [MOD q], f n

def mass (X : ℕ) (f : ℕ → ℝ) := ∑ n ∈ Icc 1 X, f n

def missing (X : ℕ) (f : ℕ → ℝ) (r : ℕ) :=
  ∑ n ∈ Icc 1 X with ¬ n.Coprime r, f n

def twist (X : ℕ) (f : ℕ → ℝ) (r : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) :=
  ∑ n ∈ Icc 1 X, if n.Coprime r then (f n:ℂ) * χ (n:ZMod d) else 0

def prim (X : ℕ) (f : ℕ → ℝ) (r d : ℕ) :=
  ∑ χ ∈ (primitiveCharacters d).erase 1, ‖twist X f r χ‖

/-- At modulus q, the primitive conductor d carries the auxiliary
coprimality mask q/d. The principal contribution is kept separately. -/
def major (X : ℕ) (f : ℕ → ℝ) (q : ℕ) :=
  (∑ d ∈ q.divisors, prim X f (q/d) d / (q.totient:ℝ)) +
    missing X f q / (q.totient:ℝ)

variable {X q d t r Q : ℕ} {f : ℕ → ℝ}

theorem missingNonneg (hf : ∀ n, 0 ≤ f n) (X r : ℕ) :
    0 ≤ missing X f r := sum_nonneg fun n _ => hf n

theorem primNonneg (X : ℕ) (f : ℕ → ℝ) (r d : ℕ) :
    0 ≤ prim X f r d := sum_nonneg fun _ _ => norm_nonneg _

theorem majorNonneg (hf : ∀ n, 0 ≤ f n) (X q : ℕ) :
    0 ≤ major X f q :=
  add_nonneg (sum_nonneg fun _ _ => div_nonneg (primNonneg _ _ _ _) (Nat.cast_nonneg _))
    (div_nonneg (missingNonneg hf _ _) (Nat.cast_nonneg _))

private theorem principal [NeZero q] (hf : ∀ n, 0 ≤ f n) (X : ℕ) :
    ‖(∑ n ∈ Icc 1 X, (f n:ℂ)) -
      ∑ n ∈ Icc 1 X, (f n:ℂ) * (1 : DirichletCharacter ℂ q) (n:ZMod q)‖ =
      missing X f q := by
  rw [← sum_sub_distrib]
  have h : (∑ n ∈ Icc 1 X, ((f n:ℂ) -
      (f n:ℂ) * (1 : DirichletCharacter ℂ q) (n:ZMod q))) = (missing X f q : ℂ) := by
    rw [missing,sum_filter,Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    by_cases e : n.Coprime q
    · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr e)]
      simp [e]
    have u := (ZMod.isUnit_iff_coprime n q).not.mpr e
    rw [MulChar.map_nonunit _ u]
    simp [e]
  rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (missingNonneg hf _ _)]

private theorem imprimitive (X : ℕ) (f : ℕ → ℝ) (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ Icc 1 X, (f n:ℂ)*χ (n:ZMod q)) =
      twist X f (q/χ.conductor) χ.primitiveCharacter := by
  refine sum_congr rfl fun n _ => ?_
  have e := BombieriVinogradov.DirichletCharacter.natCast_sub_primitiveCharacter_eq χ n
  by_cases c : n.Coprime q
  · rw [if_pos c] at e
    rw [if_pos (Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd χ.conductor_dvd_level) c),
      sub_eq_zero.mp e]
  rw [χ.map_nonunit ((ZMod.isUnit_iff_coprime n q).not.mpr c),mul_zero]
  split
  · rename_i h
    have t : ¬n.Coprime χ.conductor := by
      intro a
      have z := Nat.coprime_mul_iff_right.mpr ⟨a,h⟩
      rw [Nat.mul_div_cancel' χ.conductor_dvd_level] at z
      exact c z
    rw [χ.primitiveCharacter.map_nonunit ((ZMod.isUnit_iff_coprime _ _).not.mpr t),mul_zero]
  rfl

theorem control (X : ℕ) (hf : ∀ n, 0 ≤ f n) (qp : 0 < q) (ht : t.Coprime q) :
    |residue X f q t - mass X f/(q.totient:ℝ)| ≤ major X f q := by
  let : NeZero q := ⟨qp.ne'⟩
  let a := (ZMod.isUnit_iff_coprime t q).mpr ht
  have h := BombieriVinogradov.DirichletCharacter.norm_totient_mul_residue_sub_sum_le
    a.unit (Icc 1 X) (fun n => (f n:ℂ))
  have er : (∑ n ∈ Icc 1 X, if (a.unit:ZMod q) = (n:ZMod q) then (f n:ℂ) else 0) =
      (residue X f q t:ℂ) := by
    rw [residue,sum_filter,Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    by_cases e : n ≡ t [MOD q]
    · have he := ((ZMod.natCast_eq_natCast_iff n t q).mpr e).symm
      simp [he,e]
    have he : (t:ZMod q) ≠ (n:ZMod q) := fun z => e ((ZMod.natCast_eq_natCast_iff n t q).mp z.symm)
    simp [he,e]
  rw [er,principal hf,← Complex.ofReal_sum,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  simp_rw [imprimitive] at h
  rw [BombieriVinogradov.DirichletCharacter.sum_nonprincipal_eq_sum_primitive_conductors
    (fun d χ => ‖twist X f (q/d) χ‖)] at h
  have e := BombieriVinogradov.RealAnalysis.abs_sub_div_le_of_abs_mul_sub_le
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr qp)) h
  rw [major,← Finset.sum_div,← add_div]
  exact e

/-- Lift to freely varying r and d before estimating the primitive means.
The inequality on φ(dr) works also when the two factors intersect. -/
theorem lift (X Q : ℕ) (f : ℕ → ℝ) :
    ∑ q ∈ Icc 1 Q, major X f q ≤
      (∑ r ∈ Icc 1 Q, (∑ d ∈ Icc 1 Q, prim X f r d / (d.totient:ℝ)) *
        (1 / (r.totient:ℝ))) +
      ∑ q ∈ Icc 1 Q, missing X f q / (q.totient:ℝ) := by
  unfold major
  rw [sum_add_distrib]
  apply add_le_add_left
  have h := BombieriVinogradov.sum_divisors_le_sum_product Q
    (fun n d => prim X f (n/d) d / (n.totient:ℝ))
    (fun d r => prim X f r d / (d.totient:ℝ) * (1 / (r.totient:ℝ)))
    (fun n d hn hd => BombieriVinogradov.div_totient_le_divisor_quotient_weight
      (show 1 ≤ n from (mem_Icc.mp (show n ∈ Icc 1 Q from hn)).1) (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_mem_divisors hd)
      _ (primNonneg _ _ _ _))
    (fun _ _ _ _ => mul_nonneg (div_nonneg (primNonneg _ _ _ _) (by positivity)) (by positivity))
  rw [sum_comm] at h
  simp_rw [sum_mul]
  exact h

#print axioms control
#print axioms lift
end Gap287.G41.SBV
