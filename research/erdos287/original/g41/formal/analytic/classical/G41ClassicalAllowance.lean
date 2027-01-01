import G41ClassicalFixed
import G41Divisors

/-! Supply the uniform divisor bound directly at the G41 logarithmic
height. The input G41Divisors is g41/formal/support/G41Divisors.lean.
This step requires neither an exceptional set nor a divisor average. -/
noncomputable section
namespace Gap287.G41.Smooth
open Real
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {w q ρ s m U D C : ℝ} {r h : ℕ} {A : ℤ}

theorem Domain.fromExponents {k : ℕ}
    (wp : 1 ≤ w) (kb : 10^60 ≤ k) (hl : 6000*4083*(k:ℝ)^2 < log w)
    (ql : 0 ≤ q) (qh : q ≤ 0.025) (l : 0.49999999995 ≤ q+ρ+s)
    (v : ρ+s ≤ 0.57452) (ml : 0.465 ≤ m) (mh : m ≤ q+ρ+s+0.000001)
    (rh : ρ ≤ 0.185001) (sh : s ≤ 0.406) : Domain w (q*w) (ρ*w) (s*w) (m*w) := by
  have w₀ := zero_le_one.trans wp
  have kp : (10:ℝ)^60 ≤ k := by exact_mod_cast kb
  have big : 10^60 ≤ log w := by
    nlinarith only [kp,hl,mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg (α := ℝ) k)]
  refine ⟨wp,big,mul_nonneg ql w₀,mul_le_mul_of_nonneg_right qh w₀,?_,?_,
    mul_le_mul_of_nonneg_right ml w₀,?_,mul_le_mul_of_nonneg_right rh w₀,
    mul_le_mul_of_nonneg_right sh w₀⟩
  · simpa only [add_mul] using mul_le_mul_of_nonneg_right l w₀
  · simpa only [add_mul] using mul_le_mul_of_nonneg_right v w₀
  simpa only [add_mul] using mul_le_mul_of_nonneg_right mh w₀

def allowance (w : ℝ) : ℝ := exp (w / 10^55)

theorem Domain.fixedCost (z : Domain w q ρ s m) (t : ℕ) (ht : (t:ℝ) ≤ 10^56) :
    ((((t^t)^(2^t)) : ℕ):ℝ) ≤ exp (slack w) := by
  have e := (z.spectralExponent (3*t) (by push_cast; linarith only [ht])).le
  have c : ((2^(3*t):ℕ):ℝ) = (2:ℝ)^(3*t) := by norm_cast
  rw [← c,Real.rpow_natCast] at e
  exact le_trans (by exact_mod_cast Gap287.G41.Divisors.allowance t) e

theorem Domain.divisor (z : Domain w q ρ s m) (n : ℕ) (hn : (n:ℝ) ≤ capX w) :
    (n.divisors.card:ℝ) ≤ allowance w := by
  have bound (t : ℕ) (eq : (t:ℝ) = 10^56) (ht : 0 < t) :
      (n.divisors.card:ℝ) ≤ allowance w := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (exp_pos _).le ht.ne').mp
    calc
      _ ≤ ((((t^t)^(2^t)) : ℕ):ℝ) * n := by
        exact_mod_cast Gap287.G41.Divisors.globalBound (n := n) ht
      _ ≤ exp (slack w) * capX w :=
        mul_le_mul (z.fixedCost t eq.le) hn (Nat.cast_nonneg _) (exp_pos _).le
      _ ≤ _ := by
        change exp (slack w) * exp (3*w) ≤ exp (w / 10^55)^t
        rw [← exp_add,← exp_nat_mul,eq]
        apply exp_le_exp.mpr
        unfold slack
        linarith only [z.pos]
  exact bound (10^56) (by norm_num) (by positivity)

theorem Scales.fit (p : Scales w q ρ s m r h A U D C) :
    Fit w q ρ s m r h A U D C (allowance w) := by
  refine ⟨p,one_le_exp_iff.mpr (by linarith only [p.domain.pos]),
    ⟨(exp_pos _).le,exp_le_exp.mpr ?_⟩,p.domain.divisor⟩
  unfold slack
  linarith only [p.domain.pos]

#print axioms Domain.fromExponents
#print axioms Domain.divisor
#print axioms Scales.fit
end Gap287.G41.Smooth
end
