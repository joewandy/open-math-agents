import G41DoubleBudget
import G41DoublePhi

/-! Direct specialization to the pinned DICutoff majorant of an interval
inside [M,4M]. It supplies the long scale and both derivative charges. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

variable {M W d v₀ : ℝ} {j : ℕ}

def phiWindow (hj : 2 ≤ j) (m1 : 1 ≤ M) : Window where
  ψ := major j (zero_lt_one.trans_le m1)
  Y := ⌈5*M⌉₊
  M := M
  C := amplitude j 2
  mp := zero_lt_one.trans_le m1
  cp := (by norm_num : (1:ℝ) ≤ 6).trans (coefficientSix _)
  size := by
    have a := Nat.ceil_lt_add_one (show 0 ≤ 5*M by linarith)
    exact (a.le.trans (show 5*M+1 ≤ M*6 by linarith)).trans
      (mul_le_mul_of_nonneg_left (coefficientSix _) (by linarith))
  supp := by
    intro x z
    have t : x < 0 ∨ 5*M < x := z.imp_right fun h => (Nat.le_ceil _).trans_lt h
    rw [majorApply,phiZero _ (zero_lt_one.trans_le m1) x t,Complex.ofReal_zero]
  real := by
    intro x
    rw [majorApply,Complex.star_def,Complex.conj_ofReal]
  pos := by
    intro u _
    rw [majorApply,Complex.ofReal_re]
    exact (DICutoff.phi_bounds j _).1
  bounded := by
    intro u _
    rw [majorApply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (DICutoff.phi_bounds _ _).1]
    exact (DICutoff.phi_bounds _ _).2
  mass := (majorMass _ (zero_lt_one.trans_le m1)).trans
    (mul_le_mul_of_nonneg_left ((by norm_num : (5:ℝ) ≤ 6).trans (coefficientSix _)) (by linarith))
  deriv := majorDerivative _ _ (zero_lt_one.trans_le m1) (hj.trans (Nat.le_succ _))

theorem phiWindowOn (hj : 2 ≤ j) (m1 : 1 ≤ M) {α : I → ℕ → ℂ}
    (h : ∀ i ∈ f.outside, ∀ u ∈ Icc 0 (phiWindow hj m1).Y,
      α i u ≠ 0 → M ≤ u ∧ (u:ℝ) ≤ 4*M) :
    ∀ i ∈ f.outside, ∀ u ∈ Icc 0 (phiWindow hj m1).Y,
      α i u ≠ 0 → (phiWindow hj m1).ψ u = 1 := by
  intro i hi u hu e
  exact majorOne j (zero_lt_one.trans_le m1) (h i hi u hu e).1 (h i hi u hu e).2

theorem phiWindowFourier (hj : 2 ≤ j) (m1 : 1 ≤ M) (t : ℝ) :
    (𝓕 (phiWindow hj m1).ψ) t = (M:ℂ) * (𝓕 (DICutoff.schwartzPhi j)) (M*t) :=
  majorFourier j (zero_lt_one.trans_le m1) t

namespace Layout
variable (g : Layout w f D F H U P S R)
include g

theorem periodUpper {i : Index I J} (hi : i ∈ f.indices) :
    (period (f.fst i) (f.snd i):ℝ) ≤ (g.shared i.1:ℝ)*(U:ℝ)^2 := by
  obtain ⟨a,b,c⟩ := f.mem.mp hi
  have t : (1:ℝ) ≤ delta (f.fst i) (f.snd i) := by
    exact_mod_cast (show 1 ≤ delta (f.fst i) (f.snd i) from deltaPos _ _)
  apply (le_mul_of_one_le_right (Nat.cast_nonneg _) t).trans
  rw [← Nat.cast_mul,periodEq (g.same hi),Nat.cast_mul,Nat.cast_mul,
    show (f.fst i).s = g.shared i.1 from (g.valid _ a _ b).1,pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (Nat.cast_le.mpr (g.bound _ a _ b))
    (Nat.cast_le.mpr (g.bound _ a _ c)) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

theorem ratios (wp : 0 < W)
    (h : ∀ i ∈ f.outside, (g.shared i:ℝ)*(U:ℝ)^2 ≤ w.M*W*d) :
    ∀ i ∈ f.indices, (period (f.fst i) (f.snd i):ℝ)/(w.M*W) ≤ d := by
  intro i hi
  apply (div_le_iff₀ (mul_pos w.mp wp)).mpr
  rw [mul_comm d]
  exact (g.periodUpper hi).trans (h _ (f.mem.mp hi).1)
end Layout

/-- The size guards here are just for the first Poisson truncation. In
particular no lower bound 1 on W is imposed. -/
def firstCutoff (hj : 2 ≤ j) (m1 : 1 ≤ M)
    (g : Layout (phiWindow hj m1) f D F H U P S R)
    (j0 : 10^20 ≤ j) (v1 : 1 ≤ v₀)
    (mu : M ≤ Real.exp (3*v₀)) (wp : 0 < W) (wu : W ≤ Real.exp (3*v₀))
    (dp : 0 ≤ d) (du : 16*((j:ℝ)+1)*d ≤ Real.exp (-v₀/10^15))
    (h : ∀ i ∈ f.outside, (g.shared i:ℝ)*(U:ℝ)^2 ≤ M*W*d) :
    Cutoff (phiWindow hj m1) f W where
  j := j
  d := d
  E := amplitude j j
  order := hj
  hp := wp
  deriv := majorDerivative j j (zero_lt_one.trans_le m1) (Nat.le_succ _)
  periods := g.ratios wp h
  small := smallTail j0 v1 (zero_lt_one.trans_le m1) mu wp wu dp du

#print axioms phiWindow
#print axioms phiWindowFourier
#print axioms firstCutoff
end Gap287.G41.Double
