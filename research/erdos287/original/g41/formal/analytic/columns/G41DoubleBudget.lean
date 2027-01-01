import G41DoublePhysical
import G41DoubleMean

/-! The square before the reciprocal-modulus transformations, with a single
finite nonzero sum left. The cut may be empty when the Fourier height is
strictly between zero and one. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

variable {W : ℝ}

/-- Quantitative sufficient conditions for the Fourier tail to be at most
one reciprocal period per tuple. -/
structure Cutoff (w : Window) (f : Family I J) (W : ℝ) where
  j : ℕ
  E : ℝ
  d : ℝ
  order : 2 ≤ j
  hp : 0 < W
  deriv : w.M ^ j * (∫ x : ℝ, ‖iteratedDeriv j (w.ψ : ℝ → ℂ) x‖) ≤ w.M * E
  periods : ∀ t ∈ f.indices,
    (period (f.fst t) (f.snd t):ℝ) / (w.M * W) ≤ d
  small : 4 * (w.M * E) * d ^ j * W^2 ≤ 1

theorem Cutoff.tail (c : Cutoff w f W) {t : Index I J} (ht : t ∈ f.indices) (m n : ℕ) :
    ‖actual w (f.fst t) (f.snd t) m n - shortFreq w W (f.fst t) (f.snd t) m n‖ ≤
      (period (f.fst t) (f.snd t):ℝ)⁻¹ := by
  have p : 0 < (period (f.fst t) (f.snd t):ℝ) := by exact_mod_cast periodPos _ _
  apply ((tailBound _ _ _ m n c.hp c.order).trans
    (tailScale w c.hp p (c.periods t ht) c.deriv)).trans
  apply le_trans _ (mul_le_of_le_one_right (inv_nonneg.mpr p.le) c.small)
  exact le_of_eq (by ring)

def unitCost (N : ℕ) (P S R B : ℝ) := (N:ℝ)^2 * B^2 * (37*P^5/(S*R))

def remainder (w : Window) (f : Family I J) (D N : ℕ) (W : ℝ) (β : ℕ → ℂ) :=
  f.collect (remaining w D N W β)

namespace Layout
variable (g : Layout w f D F H U P S R)
include g

theorem uniformRound {t : Index I J} (ht : t ∈ f.indices) (m n : ℕ) :
    ‖rounding w (f.fst t) (f.snd t) m n‖ ≤ 36*P^5/(S*R) := by
  obtain ⟨hi,hj,hk⟩ := f.mem.mp ht
  exact roundCost _ _ _ _ _ (one_le_mul_of_one_le_of_one_le g.sp g.rp) g.pp g.cp
    (g.lowerQ hi hj) (g.lowerQ hi hk) (g.cap _ hi _ hj) (g.cap _ hi _ hk) (g.periods _ ht)

theorem uniformTail (c : Cutoff w f W) {t : Index I J} (ht : t ∈ f.indices) (m n : ℕ) :
    ‖actual w (f.fst t) (f.snd t) m n - shortFreq w W (f.fst t) (f.snd t) m n‖ ≤
      P^5/(S*R) := by
  apply (c.tail ht m n).trans
  rw [← one_div]
  have l : (f.fst t).q ≤ period (f.fst t) (f.snd t) :=
    Nat.le_of_dvd (periodPos _ _) (Nat.dvd_lcm_left _ _)
  exact div_le_div₀ (by have := g.p0; positivity) (one_le_pow₀ g.pp)
    (mul_pos g.spos g.rpos)
    ((g.lowerQ (f.mem.mp ht).1 (f.mem.mp ht).2.1).trans (Nat.cast_le.mpr l))

theorem reducePoint (s : Short F Rc H U N P B ε κ β γ)
    (c : Cutoff w f W) {t : Index I J} (ht : t ∈ f.indices) :
    let x := f.fst t
    let y := f.snd t
    ‖pair w N β x y - remaining w D N W β x y‖ ≤
      (‖main w N β x y‖ + B^2 * ((w.M*w.C/period x y)*lost D N x y)) +
      unitCost N P S R B + B^2*physical w D N β x y := by
  have pp := g.p0
  have sp := g.spos
  have rp := g.rpos
  intro x y
  apply (reduce w x y (D:=D) s.bounded (g.uniformRound ht)
    (by positivity) (g.uniformTail c ht)).trans_eq
  unfold unitCost
  ring

def budget (D U N Rc H : ℕ) (M P S R B ε κ : ℝ) :=
  P^2 * (meanCost D U N Rc H M P S R B ε κ +
    S*P*(P*U)^2 * unitCost N P S R B + B^2*physicalCost D N M P S)

theorem total (s : Short F Rc H U N P B ε κ β γ)
    (c : Cutoff w f W) (A : Targets g) (h : Hits w f N P β) :
    ‖f.square w N β - remainder w f D N W β‖ ≤
      budget D U N Rc H w.M P S R B ε κ := by
  have pp := g.p0
  have sp := g.spos
  have rp := g.rpos
  have cost : 0 ≤ unitCost N P S R B := by unfold unitCost; positivity
  unfold Family.square remainder Family.collect
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have e (t : Index I J) (ht : t ∈ f.indices) :
      let x := f.fst t
      let y := f.snd t
      ‖f.factor t * pair w N β x y - f.factor t * remaining w D N W β x y‖ ≤
        P^2 * ((‖main w N β x y‖ + B^2 * ((w.M*w.C/period x y)*lost D N x y)) +
          unitCost N P S R B + B^2*physical w D N β x y) := by
    intro x y
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (g.factor ht) (g.reducePoint s c ht) (norm_nonneg _) (sq_nonneg _)
  apply (sum_le_sum e).trans
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (g.means s) (mul_le_mul_of_nonneg_right g.card cost))
      (mul_le_mul_of_nonneg_left (g.physicalBound A h) (sq_nonneg B))) (sq_nonneg P)

theorem firstSquare (s : Short F Rc H U N P B ε κ β γ)
    (c : Cutoff w f W) (A : Targets g) (h : Hits w f N P β)
    (α : I → ℕ → ℂ) (on : ∀ i ∈ f.outside, ∀ u ∈ Icc 0 w.Y, α i u ≠ 0 → w.ψ u = 1) :
    ‖f.weighted w N β α‖ ^ 2 ≤ f.energy w α *
      (‖remainder w f D N W β‖ + budget D U N Rc H w.M P S R B ε κ) := by
  apply (f.cauchy w N β α on).trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have tr := norm_add_le (remainder w f D N W β) (f.square w N β - remainder w f D N W β)
  rw [show remainder w f D N W β + (f.square w N β - remainder w f D N W β) =
    f.square w N β by abel] at tr
  exact tr.trans (add_le_add le_rfl (g.total s c A h))

#print axioms Cutoff.tail
#print axioms total
#print axioms firstSquare
end Layout
end Gap287.G41.Double
