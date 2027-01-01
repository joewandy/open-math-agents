import G41DoubleBudget

/-! All constants in the first square on the scale M N² / S. The restoration
term ε is charged independently of B, which is essential at the final
Cauchy step. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

def reference (N : ℕ) (M S : ℝ) := M*(N:ℝ)^2/S

def shortError (Rc H N : ℕ) (κ : ℝ) :=
  (Rc:ℝ)*κ + 72*((Rc:ℝ)⁻¹ + (H:ℝ)/N)

def relative (D N Rc H : ℕ) (M P S R B ε κ : ℝ) :=
  P^13 * (shortError Rc H N κ + 6*ε +
    B^2 * (10*(S/N) + 8*(D:ℝ)⁻¹ + 37*(S*R/M)))

namespace Layout

def polynomial (P B ε a b c k t l : ℝ) :=
  P^11*t^2*k +
    P^7*t^2 * (6*P^2*ε + B^2*((3+l)*a+b)) +
    P^6*t^2*b * (B^2*(2+P)) +
    37*P^10*t^2*B^2*c +
    2*P^6*B^2 * ((1+l)*a+b + P^2*(b+P*a))

set_option maxHeartbeats 6000000 in
theorem budgetIdentity (D U N Rc H : ℕ) (M P S R B ε κ : ℝ)
    (mp : 0 < M) (sp : 0 < S) (rp : 0 < R) (np : 0 < N) :
    budget D U N Rc H M P S R B ε κ =
      reference N M S * polynomial P B ε (S/N) (D:ℝ)⁻¹ (S*R/M)
        (shortError Rc H N κ) (U/R) (1+Real.log N) := by
  unfold budget meanCost physicalCost tripleCost scale unitCost meanA meanB smallBill
    reference polynomial
  rw [show ratioCost Rc H N P κ = P^4 * shortError Rc H N κ from rfl]
  have n0 : (N:ℝ) ≠ 0 := by exact_mod_cast np.ne'
  field_simp
  ring

theorem polynomialBound {P B ε a b c k t l : ℝ}
    (pp : 1 ≤ P) (ep : 0 ≤ ε) (ap : 0 ≤ a) (bp : 0 ≤ b) (cp : 0 ≤ c)
    (kp : 0 ≤ k) (tp : 0 ≤ t) (tu : t ≤ P) (lp : 0 ≤ l) (lu : l ≤ P) :
    polynomial P B ε a b c k t l ≤
      P^13 * (k + 6*ε + B^2*(10*a + 8*b + 37*c)) := by
  have p := zero_le_one.trans pp
  calc
    _ ≤ polynomial P B ε a b c k P P := by unfold polynomial; gcongr
    _ = P^13*k + P^11*(6*ε) + P^9*(3*B^2*a) + P^10*(B^2*a) +
        P^9*(B^2*b) + P^8*(2*B^2*b) + P^9*(B^2*b) +
        P^12*(37*B^2*c) + P^6*(2*B^2*a) + P^7*(2*B^2*a) +
        P^6*(2*B^2*b) + P^8*(2*B^2*b) + P^9*(2*B^2*a) := by
      unfold polynomial
      ring
    _ ≤ P^13*k + P^13*(6*ε) + P^13*(3*B^2*a) + P^13*(B^2*a) +
        P^13*(B^2*b) + P^13*(2*B^2*b) + P^13*(B^2*b) +
        P^13*(37*B^2*c) + P^13*(2*B^2*a) + P^13*(2*B^2*a) +
        P^13*(2*B^2*b) + P^13*(2*B^2*b) + P^13*(2*B^2*a) := by
      gcongr <;> norm_num
    _ = _ := by ring

variable (g : Layout w f D F H U P S R)
include g

theorem budgetBound (s : Short F Rc H U N P B ε κ β γ) (ln : 1+Real.log N ≤ P) :
    budget D U N Rc H w.M P S R B ε κ ≤
      reference N w.M S * relative D N Rc H w.M P S R B ε κ := by
  have sp := g.spos
  have rp := g.rpos
  have mp := w.mp
  have kp := s.kp
  rw [budgetIdentity _ _ _ _ _ _ _ _ _ _ _ _ mp sp rp s.np]
  exact mul_le_mul_of_nonneg_left
    (polynomialBound g.pp s.ep (by positivity) (by positivity) (by positivity)
      (by unfold shortError; positivity) (by positivity) ((div_le_iff₀ rp).mpr g.upper)
      (add_nonneg zero_le_one (Real.log_natCast_nonneg N)) ln)
    (by unfold reference; positivity)

theorem relativeBound (s : Short F Rc H U N P B ε κ β γ) (ln : 1+Real.log N ≤ P)
    {W : ℝ} (c : Cutoff w f W) (A : Targets g) (h : Hits w f N P β) :
    ‖f.square w N β - remainder w f D N W β‖ ≤
      reference N w.M S * relative D N Rc H w.M P S R B ε κ :=
  (g.total s c A h).trans (g.budgetBound s ln)

theorem returnBound (s : Short F Rc H U N P B ε κ β γ) (ln : 1+Real.log N ≤ P)
    {W : ℝ} (c : Cutoff w f W) (A : Targets g) (h : Hits w f N P β)
    (α : I → ℕ → ℂ) (on : ∀ i ∈ f.outside, ∀ u ∈ Icc 0 w.Y, α i u ≠ 0 → w.ψ u = 1)
    {Λ Z : ℝ}
    (energy : f.energy w α ≤ w.M*S*Λ)
    (nonzero : ‖remainder w f D N W β‖ ≤ reference N w.M S * Z) :
    ‖f.weighted w N β α‖ ^ 2 ≤
      (w.M*N)^2 * (Λ * (Z + relative D N Rc H w.M P S R B ε κ)) := by
  have e0 : 0 ≤ f.energy w α :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have b0 : 0 ≤ budget D U N Rc H w.M P S R B ε κ :=
    (norm_nonneg _).trans (g.total s c A h)
  have sc := g.spos
  apply (g.firstSquare s c A h α on).trans
  apply (mul_le_mul energy (add_le_add nonzero (g.budgetBound s ln))
    (add_nonneg (norm_nonneg _) b0) (e0.trans energy)).trans_eq
  unfold reference
  field_simp

#print axioms budgetIdentity
#print axioms budgetBound
#print axioms relativeBound
#print axioms returnBound
end Layout
end Gap287.G41.Double
