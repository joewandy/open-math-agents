import G41DoubleReturn

/-! A rational sufficient margin for the first square. The exponent
comparison is reduced to elementary inequalities between positive reals. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

structure Margin (D N Rc H : ℕ) (M P S R B κ : ℝ) : Prop where
  large : 1 ≤ B
  rc : B ≤ Rc
  low : (Rc:ℝ)*κ ≤ 1/B
  high : (H:ℝ)*B ≤ N
  discard : B^3 ≤ D
  length : S*B^3 ≤ N
  moving : S*R*B^3 ≤ M

theorem powerCharge {u v B : ℝ} (bp : 0 < B) (vp : 0 < v) (p : u*B^3 ≤ v) :
    B^2*(u/v) ≤ 1/B := by
  rw [← mul_div_assoc,div_le_div_iff₀ vp bp,one_mul]
  exact (show B^2*u*B = u*B^3 by ring).trans_le p

theorem marginCost {M : ℝ} (mp : 0 < M) (np : 1 ≤ N) (pp : 1 ≤ P)
    (m : Margin D N Rc H M P S R B κ) :
    relative D N Rc H M P S R B (P/B) κ ≤ 206*P^14/B := by
  have bp := zero_lt_one.trans_le m.large
  have p := zero_lt_one.trans_le pp
  have n : 0 < (N:ℝ) := by exact_mod_cast np
  have dp := (pow_pos bp 3).trans_le m.discard
  have rc : (Rc:ℝ)⁻¹ ≤ 1/B := by
    rw [← one_div]
    exact div_le_div_of_nonneg_left zero_le_one bp m.rc
  have h : (H:ℝ)/N ≤ 1/B :=
    (div_le_div_iff₀ n bp).mpr (by rw [one_mul]; exact m.high)
  have d : B^2*(D:ℝ)⁻¹ ≤ 1/B := by
    simpa only [one_div] using powerCharge bp dp
      (show 1*B^3 ≤ (D:ℝ) from by rw [one_mul]; exact m.discard)
  have a := powerCharge bp n m.length
  have c := powerCharge bp mp m.moving
  have b : B^2*(10*(S/N) + 8*(D:ℝ)⁻¹ + 37*(S*R/M)) ≤
      10*(1/B) + 8*(1/B) + 37*(1/B) := by
    calc
      _ = 10*(B^2*(S/N)) + 8*(B^2*(D:ℝ)⁻¹) + 37*(B^2*(S*R/M)) := by ring
      _ ≤ _ := by gcongr
  have o : 1/B ≤ P/B := div_le_div_of_nonneg_right pp bp.le
  have e : shortError Rc H N κ ≤ 145*(1/B) := by
    unfold shortError
    linarith only [m.low,rc,h]
  unfold relative
  calc
    _ ≤ P^13 * (145*(1/B) + 6*(P/B) + (10*(1/B)+8*(1/B)+37*(1/B))) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add e le_rfl) b) (by positivity)
    _ ≤ P^13 * (206*(P/B)) := mul_le_mul_of_nonneg_left
      (by linarith only [o]) (by positivity)
    _ = _ := by ring

namespace Layout
variable (g : Layout w f D F H U P S R)
include g

theorem chargeTruncated (s : Short F Rc H U N P B (P/B) κ β γ)
    (m : Margin D N Rc H w.M P S R B κ) (ln : 1+Real.log N ≤ P)
    {W : ℝ} (c : Cutoff w f W) (A : Targets g) (h : Hits w f N P β)
    (α : I → ℕ → ℂ) (on : ∀ i ∈ f.outside, ∀ u ∈ Icc 0 w.Y, α i u ≠ 0 → w.ψ u = 1)
    {Λ Z E : ℝ} (energy : f.energy w α ≤ w.M*S*Λ)
    (nonzero : ‖spectral w f D N W β‖ ≤ reference N w.M S * Z)
    (ep : 0 ≤ E) (cost : Λ * (Z + 206*P^14/B) ≤ E^2) :
    ‖f.weighted w N β α‖ ≤ w.M*N*E := by
  have l : 0 ≤ Λ := nonneg_of_mul_nonneg_right
    ((sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans energy)
    (mul_pos w.mp g.spos)
  exact g.charge s ln c A h α on energy nonzero ep
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (marginCost w.mp s.np g.pp m)) l).trans cost)

theorem quarter (s : Short F Rc H U N P B (P/B) κ β γ)
    (m : Margin D N Rc H w.M P S R B κ) (ln : 1+Real.log N ≤ P)
    {W : ℝ} (c : Cutoff w f W) (A : Targets g) (h : Hits w f N P β)
    (α : I → ℕ → ℂ) (on : ∀ i ∈ f.outside, ∀ u ∈ Icc 0 w.Y, α i u ≠ 0 → w.ψ u = 1)
    (energy : f.energy w α ≤ w.M*S*P^2)
    (nonzero : ‖spectral w f D N W β‖ ≤ reference N w.M S * (1/B))
    (fit : 207*P^16 ≤ Real.sqrt B) :
    ‖f.weighted w N β α‖ ≤ w.M*N*(Real.sqrt (Real.sqrt B))⁻¹ := by
  have pp := g.pp
  have bp := zero_lt_one.trans_le m.large
  have p := zero_lt_one.trans_le pp
  apply g.chargeTruncated s m ln c A h α on energy nonzero (by positivity)
  have sq := Real.sqrt_pos.mpr bp
  rw [inv_pow,Real.sq_sqrt sq.le]
  calc
    _ ≤ P^2 * (P^14/B + 206*P^14/B) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (div_le_div_of_nonneg_right (one_le_pow₀ pp) bp.le) le_rfl) (sq_nonneg _)
    _ = 207*P^16/B := by ring
    _ ≤ Real.sqrt B / B := div_le_div_of_nonneg_right fit bp.le
    _ = _ := by
      rw [← one_div,div_eq_div_iff bp.ne' sq.ne',Real.mul_self_sqrt bp.le,one_mul]

#print axioms marginCost
#print axioms chargeTruncated
#print axioms quarter
end Layout
end Gap287.G41.Double
