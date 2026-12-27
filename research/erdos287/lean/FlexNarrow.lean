import OddElementary

/-!
Find a prime band of relative width one percent by telescoping the
elementary theta estimates. This leaves room for a full column band
in a much wider relative interval.
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real Rect OddSupport
open scoped Classical

def narrow (v : ℝ) := band (0.99*v) v

structure Rich (y v : ℝ) : Prop where
  low : 0.29*y ≤ v
  high : v ≤ y
  weight : 0.001*y ≤ ∑ j ∈ narrow v, log (j:ℝ)

theorem select_rich {y : ℝ} (big : 3000000 ≤ y) : ∃ v, Rich y v := by
  have yp : 0 < y := by linarith
  let t := fun i : ℕ => (0.99:ℝ)^i*y
  let f := fun i : ℕ => Chebyshev.theta (t i)
  have ratio : 0.29 ≤ (0.99:ℝ)^120 ∧ (0.99:ℝ)^120 ≤ 0.30 := by norm_num
  have low (i : ℕ) (hi : i ∈ range 120) : 0.29*y ≤ t i :=
    mul_le_mul_of_nonneg_right (ratio.1.trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_range.mp hi).le)) yp.le
  have high (i : ℕ) : t i ≤ y :=
    mul_le_of_le_one_left yp.le (pow_le_one₀ (by norm_num) (by norm_num))
  by_contra fail
  have mass (i : ℕ) (hi : i ∈ range 120) : f i - f (i+1) ≤ 0.001*y := by
    have pos := low i hi
    by_contra! h
    have step : t (i+1) = 0.99*t i := by unfold t; rw [pow_succ]; ring
    unfold f at h
    rw [step] at h
    exact fail ⟨t i,pos,high i,by rw [narrow,band_weight (by linarith)]; exact h.le⟩
  have cap := sum_le_sum mass
  rw [Finset.sum_range_sub',sum_const,card_range,nsmul_eq_mul] at cap
  have start : 0.65*y ≤ f 0 := by simpa [f,t] using theta_elementary big
  have finish : f 120 ≤ 1.4*(0.30*y) :=
    (theta_elementary_upper (show 0 ≤ t 120 by unfold t; positivity)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ratio.2 yp.le) (by norm_num))
  norm_num at cap
  linarith only [cap,start,finish,yp]

def broad (v : ℝ) := band (0.46*v) v

theorem broad_weight {y : ℝ} (big : 3000000 ≤ y) :
    0.006*y ≤ ∑ p ∈ broad y, log (p:ℝ) := by
  have yp : 0 < y := by linarith
  rw [broad,band_weight (by linarith)]
  linarith only [theta_elementary big,
    theta_elementary_upper (show 0 ≤ 0.46*y by positivity)]

#print axioms select_rich
#print axioms broad_weight
end Gap287.G23.Flex
end
