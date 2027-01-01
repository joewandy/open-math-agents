import G41DoubleKernel
import Erdos287.RootDistributionReduction.PrefixZeroMode.CarrierFirstCauchy

/-! A separate outer label for every shared choice, and two fresh independent
inner labels after squaring. The physical long coefficient may vanish on any
set, including a progression and the range of an integer dilation. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

universe u v
abbrev Index (I : Type u) (J : Type v) := Σ _ : I, J × J

structure Family (I : Type u) (J : Type v) where
  outside : Finset I
  inside : I → Finset J
  atom : I → J → Atom
  weight : I → J → ℂ

namespace Family
variable {I : Type u} {J : Type v} (f : Family I J)

def indices := f.outside.sigma fun i => f.inside i ×ˢ f.inside i
def fst (t : Index I J) := f.atom t.1 t.2.1
def snd (t : Index I J) := f.atom t.1 t.2.2
def factor (t : Index I J) := f.weight t.1 t.2.1 * star (f.weight t.1 t.2.2)

theorem mem {t : Index I J} :
    t ∈ f.indices ↔ t.1 ∈ f.outside ∧ t.2.1 ∈ f.inside t.1 ∧ t.2.2 ∈ f.inside t.1 := by
  rw [indices,mem_sigma,mem_product]

theorem sum (F : Index I J → ℂ) :
    (∑ t ∈ f.indices, F t) =
      ∑ i ∈ f.outside, ∑ j ∈ f.inside i, ∑ k ∈ f.inside i, F ⟨i,j,k⟩ := by
  simp only [indices,sum_sigma,sum_product]

theorem sumReal (F : Index I J → ℝ) :
    (∑ t ∈ f.indices, F t) =
      ∑ i ∈ f.outside, ∑ j ∈ f.inside i, ∑ k ∈ f.inside i, F ⟨i,j,k⟩ := by
  simp only [indices,sum_sigma,sum_product]

def row (N : ℕ) (β : ℕ → ℂ) (i : I) (u : ℕ) :=
  ∑ j ∈ f.inside i, f.weight i j * column N β (f.atom i j) u

def weighted (w : Window) (N : ℕ) (β : ℕ → ℂ) (α : I → ℕ → ℂ) :=
  ∑ i ∈ f.outside, ∑ u ∈ Icc 0 w.Y, α i u * f.row N β i u

def energy (w : Window) (α : I → ℕ → ℂ) :=
  ∑ i ∈ f.outside, ∑ u ∈ Icc 0 w.Y, ‖α i u‖ ^ 2

def collect (K : Atom → Atom → ℂ) :=
  ∑ t ∈ f.indices, f.factor t * K (f.fst t) (f.snd t)

def square (w : Window) (N : ℕ) (β : ℕ → ℂ) :=
  f.collect (pair w N β)

theorem expand (w : Window) (N : ℕ) (β : ℕ → ℂ) :
    f.square w N β =
      ∑ i ∈ f.outside, ∑ u ∈ Icc 0 w.Y,
        w.ψ u * (f.row N β i u * star (f.row N β i u)) := by
  rw [square,collect,f.sum]
  apply sum_congr rfl
  intro i _
  unfold factor fst snd pair row
  simp only [star_sum,star_mul,sum_mul_sum]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro u _
  dsimp
  ring

theorem cauchy (w : Window) (N : ℕ) (β : ℕ → ℂ) (α : I → ℕ → ℂ)
    (on : ∀ i ∈ f.outside, ∀ u ∈ Icc 0 w.Y, α i u ≠ 0 → w.ψ u = 1) :
    ‖f.weighted w N β α‖ ^ 2 ≤ f.energy w α * ‖f.square w N β‖ := by
  let A : I × ℕ → ℂ := fun t => α t.1 t.2
  let B : I × ℕ → ℂ := fun t => if A t = 0 then 0 else f.row N β t.1 t.2
  let U := f.outside ×ˢ Icc 0 w.Y
  have e : f.weighted w N β α = ∑ t ∈ U, A t * B t := by
    rw [weighted,sum_product]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro u _
    simp only [A,B]
    split
    · rename_i h
      rw [h,zero_mul,zero_mul]
    rfl
  have a : (∑ t ∈ U, ‖A t‖^2) = f.energy w α := by rw [sum_product];rfl
  have b : (∑ t ∈ U, ‖B t‖^2) ≤ ‖f.square w N β‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [sum_product,f.expand]
    simp only [Complex.re_sum,← complex_norm_sq,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro u hu
    simp only [A,B]
    split
    · rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (w.pos _ hu) (sq_nonneg _)
    rename_i h
    rw [on i hi u hu h,Complex.one_re,one_mul]
  rw [e,← a]
  exact (finite_column_cauchy U A B).trans
    (mul_le_mul_of_nonneg_left b (sum_nonneg fun _ _ => sq_nonneg _))

#print axioms expand
#print axioms cauchy
end Family
end Gap287.G41.Double
