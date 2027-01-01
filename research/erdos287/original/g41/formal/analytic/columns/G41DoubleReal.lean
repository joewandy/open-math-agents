import G41DoubleCauchy

/-! Real signed kernel adapter. Only the products with both coefficients
nonzero need an expansion by the unit tests. The fixed class and all long
support masks can therefore be enforced beforehand. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}


def unitTest (x : Atom) (v : ℕ) :=
  (if v ≡ x.c [MOD x.q] then (1:ℝ) else 0) -
    (if v.Coprime x.q then (x.q.totient:ℝ)⁻¹ else 0)

theorem centre (x : Atom) {v t Q : ℕ} {Gate : Prop}
    (fp : 0 < F) (q : Q = F*x.q) (cop : F.Coprime x.q)
    (fixed : v ≡ t [MOD F]) (unit : t.Coprime F)
    (ok : Gate ↔ v ≡ x.c [MOD x.q]) :
    ((if Gate then (1:ℝ) else 0) -
       (if v ≡ t [MOD F] ∧ v.Coprime Q then
         (F.totient:ℝ)/(Q.totient:ℝ) else 0)) = unitTest x v := by
  have vu : v.Coprime F := by
    rw [← ZMod.isUnit_iff_coprime,(ZMod.natCast_eq_natCast_iff _ _ _).mpr fixed]
    exact (ZMod.isUnit_iff_coprime _ _).mpr unit
  have e : (F.totient:ℝ)/(Q.totient:ℝ) = (x.q.totient:ℝ)⁻¹ := by
    rw [q,Nat.totient_mul cop,Nat.cast_mul]
    have nz : (F.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr fp).ne'
    rw [div_eq_mul_inv,mul_inv,← mul_assoc,mul_inv_cancel₀ nz,one_mul]
  rw [e,q,unitTest]
  simp only [fixed,true_and,Nat.coprime_mul_iff_right,ok]
  split_ifs <;> grind

theorem unitColumn (x : Atom) (N : ℕ) (β : ℕ → ℂ) (u : ℕ) :
    column N β x u = ∑ n ∈ Icc 1 N, β n * (unitTest x (u*n):ℂ) := by
  rw [columnEq]
  apply sum_congr rfl
  intro n _
  unfold Hit unitTest
  simp only [Nat.coprime_mul_iff_left]
  split_ifs <;> simp

namespace Family
variable (f : Family I J)

def kernel (i : I) (v : ℕ) :=
  ∑ j ∈ f.inside i, f.weight i j * (unitTest (f.atom i j) v:ℂ)

def labelled (outerWeight : I → ℂ) (v : ℕ) :=
  ∑ i ∈ f.outside, outerWeight i * f.kernel i v

theorem rowFormula (N : ℕ) (β : ℕ → ℂ) (u : ℕ) (i : I) :
    f.row N β i u = ∑ n ∈ Icc 1 N, β n * f.kernel i (u*n) := by
  simp only [row,unitColumn,kernel,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro j _
  ring

theorem weightedEq (w : Window) (N : ℕ) (β : ℕ → ℂ) (fixedWeight : I → ℂ) (a : ℕ → ℂ) :
    f.weighted w N β (fun i u => a u * fixedWeight i) =
      ∑ u ∈ Icc 0 w.Y, a u * ∑ n ∈ Icc 1 N, β n * f.labelled fixedWeight (u*n) := by
  simp only [weighted,rowFormula,labelled,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro i _
  ring

def long (T : Finset ℕ) (fixedWeight : I → ℂ) (a : ℕ → ℝ) (i : I) (u : ℕ) : ℂ :=
  (if u ∈ T then (a u:ℂ) else 0) * fixedWeight i


theorem realEq {T : Finset ℕ} (fixedWeight : I → ℂ) (a K : ℕ → ℝ)
    (inside : T ⊆ Icc 0 w.Y)
    (real : ∀ n ∈ Icc 1 N, ((β n).re:ℂ) = β n)
    (expand : ∀ u ∈ T, a u ≠ 0 → ∀ n ∈ Icc 1 N, β n ≠ 0 →
      (K (u*n):ℂ) = f.labelled fixedWeight (u*n)) :
    ((∑ u ∈ T, a u * ∑ n ∈ Icc 1 N, (β n).re * K (u*n):ℝ):ℂ) =
      f.weighted w N β (long T fixedWeight a) := by
  unfold long
  rw [f.weightedEq,Complex.ofReal_sum]
  symm
  apply Eq.trans (sum_subset inside (by
    intro u _ h
    rw [ite_eq_right h,zero_mul])).symm
  apply sum_congr rfl
  intro u hu
  rw [ite_eq_left hu,Complex.ofReal_mul,Complex.ofReal_sum]
  by_cases z : a u = 0
  · rw [z,Complex.ofReal_zero,zero_mul,zero_mul]
  congr 1
  apply sum_congr rfl
  intro n hn
  rw [Complex.ofReal_mul,real n hn]
  by_cases e : β n = 0
  · rw [e,zero_mul,zero_mul]
  rw [expand u hu z n hn e]

theorem realAbs {T : Finset ℕ} (fixedWeight : I → ℂ) (a K : ℕ → ℝ)
    (inside : T ⊆ Icc 0 w.Y)
    (real : ∀ n ∈ Icc 1 N, ((β n).re:ℂ) = β n)
    (expand : ∀ u ∈ T, a u ≠ 0 → ∀ n ∈ Icc 1 N, β n ≠ 0 →
      (K (u*n):ℂ) = f.labelled fixedWeight (u*n)) :
    |∑ u ∈ T, a u * ∑ n ∈ Icc 1 N, (β n).re * K (u*n)| =
      ‖f.weighted w N β (long T fixedWeight a)‖ := by
  rw [← f.realEq fixedWeight a K inside real expand,Complex.norm_real,Real.norm_eq_abs]

#print axioms centre
#print axioms unitColumn
#print axioms realAbs
end Family

namespace Family
theorem longOn {T : Finset ℕ} {M : ℝ} (fixedWeight : I → ℂ) (a : ℕ → ℝ)
    (box : ∀ u ∈ T, M ≤ (u:ℝ) ∧ (u:ℝ) ≤ 4*M)
    (i : I) (u : ℕ) (nz : long T fixedWeight a i u ≠ 0) : M ≤ u ∧ (u:ℝ) ≤ 4*M := by
  apply box
  by_contra h
  exact nz (by rw [long,ite_eq_right h,zero_mul])

theorem longEnergy {T : Finset ℕ} (fixedWeight : I → ℂ) (a : ℕ → ℝ)
    (inside : T ⊆ Icc 0 w.Y) (i : I) :
    (∑ u ∈ Icc 0 w.Y, ‖long T fixedWeight a i u‖^2) =
      (∑ u ∈ T, a u ^ 2) * ‖fixedWeight i‖^2 := by
  rw [sum_mul]
  symm
  apply Eq.trans _ (sum_subset inside (by
    intro u _ h
    rw [long,ite_eq_right h,zero_mul,norm_zero,zero_pow (by decide : 2 ≠ 0)]))
  apply sum_congr rfl
  intro u hu
  rw [long,ite_eq_left hu,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

#print axioms longEnergy
end Family
end Gap287.G41.Double
