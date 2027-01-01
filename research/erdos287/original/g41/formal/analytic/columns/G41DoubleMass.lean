import G41DoubleLoad
import G41DoubleSweep
import G41DoubleScalar

/-! Uniform outer and inner coefficient caps after paying both fresh
binary tags. All exterior weights are charged before the second square. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

open Gap287.G41.Projection
universe u v o₀ a₀ b₀ k₀
variable {I : Type u} {J : Type v} {O : Type o₀} {A₁ : Type a₀} {A₂ : Type b₀}
    {Label : Type k₀} {f : Family I J} {D N : ℕ} {W M : ℝ} {α : ℤ}
    {z : Allocation f D α} {β : ℕ → ℂ} {C : Finset ℕ}

variable {b : Blueprint z N O A₁ A₂}

variable {w : Window} {F H U : ℕ} {P S R X Y Q K : ℝ}

variable {A B E J₀ : ℝ}

namespace Panel
variable (d : Panel A₁ A₂) {i : A₁} {j : A₂}

theorem feeBound (hi : i ∈ d.left) (hj : j ∈ d.right)
    (hp : (((d.x i j).divisors.card):ℝ) ≤ P) :
    ‖d.fee i j‖ ≤ P^2 := by
  have p := (Nat.mul_pos (d.onePos i hi) (d.twoPos j hj)).ne'
  have a := Nat.primeFactors_mono (dvd_mul_right (d.one i) (d.two j)) p
  have b := Nat.primeFactors_mono (dvd_mul_left (d.two j) (d.one i)) p
  have f := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (card_le_card (union_subset a b))).trans
      (Erdos287.RoughMoebius.two_pow_primeFactors_card_le p)
  have q := (Nat.cast_le (α:=ℝ)).mpr f
  rw [Nat.cast_pow,Nat.cast_ofNat] at q
  rw [fee,Colour.fee,norm_pow,norm_pow,Complex.norm_ofNat]
  exact pow_le_pow_left₀ (by positivity) (q.trans hp) _

theorem chargedBound (hi : i ∈ d.left) (hj : j ∈ d.right)
    (hp : (((d.x i j).divisors.card):ℝ) ≤ P) (wa : ‖d.weight i j‖ ≤ K)
    (lp : 0 < A) (low : A ≤ d.x i j) (l : ℕ → ℂ) (lm : Stages.UnitMask l) :
    ‖d.charged.weight i j * l (d.x i j)‖ ≤ P^2*K/A := by
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (lm _)).trans
  change ‖d.fee i j * d.weight i j / (d.x i j:ℂ)‖ ≤ _
  rw [norm_div,norm_mul,Complex.norm_natCast]
  have kp := (norm_nonneg _).trans wa
  exact div_le_div₀ (by positivity)
    (mul_le_mul (d.feeBound hi hj hp) wa (norm_nonneg _) (sq_nonneg _)) lp low

#print axioms chargedBound
end Panel

namespace Event
variable (t : Event f D N W) (a : Allocation f D α)

theorem scaleBound (g : Layout w f D F H U P S R)
    (size : (t.product a:ℝ) ≤ X) :
    w.M/(t.external a:ℝ) ≤ (w.M*D/(S*R^2))*X := by
  have e := t.externalPos a
  have x := t.productPos a
  have p := w.mp
  calc
    _ = w.M * ((period (f.fst t.i) (f.snd t.i):ℝ)⁻¹) * t.product a := by
      rw [← t.productExternal a,Nat.cast_mul]
      field_simp
    _ ≤ w.M * ((D:ℝ)/(S*R^2)) * X := by
      have s := g.spos
      have r := g.rpos
      have h := g.lowerInv t.mem.1 t.active.delt
      gcongr
    _ = _ := by ring
end Event

namespace Design
variable (d : Design b C Label)

theorem outsidePrice (g : Layout w f D F H U P S R)
    (amp : ∀ o, b.Live o → ‖d.multiplier o‖ ≤ K)
    (size : ∀ s : Seed f D N, (s.product z:ℝ) ≤ X)
    (bd : ∀ n ∈ Icc 1 N, ‖β n‖ ≤ B)
    (k : O × ℤ) (hk : k ∈ (b.groups W).outer) :
    ‖d.outside w.M β k.1‖ ≤ outsideCost w.M P S R B K X D := by
  have a := amp _ (b.live hk)
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hk
  have tf : t ∈ (b.groups W).fibre ((b.groups W).key t) :=
    mem_filter.mpr ⟨ht,rfl⟩
  have x : (t.product z:ℝ) ≤ X := size t.seed
  have y := t.scaleBound z g x
  have p := t.outsideBound z g
  have l := bd _ (shortIndex t.mem.2.2.1 t.active.gp)
  have r := bd _ (shortIndex t.mem.2.2.2.1 t.active.gp)
  have b₀ := (norm_nonneg _).trans l
  have k₀ := (norm_nonneg _).trans a
  have z₀ := (Nat.cast_nonneg _).trans x
  have s := g.spos
  have r₀ := g.rpos
  have m := w.mp
  rw [outside,b.shortsEq tf,b.externalEq tf,Seed.shortWeight]
  simp only [norm_mul,norm_star,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos m,Complex.norm_natCast,outsideCost]
  exact mul_le_mul
    (mul_le_mul
      (mul_le_mul a ((mul_le_mul l r (norm_nonneg _) b₀).trans_eq (pow_two B).symm)
        (by positivity) k₀)
      y (by positivity) (by positivity))
    p (norm_nonneg _) (by positivity)

#print axioms outsidePrice
end Design
end Gap287.G41.Double
