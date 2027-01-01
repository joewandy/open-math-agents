import G41HBBlendLink
import G41HBRanges
import G41ClassicalGate

/-! Pay for all coefficient, detector and finite partition factors. Keep
the detector scale distinct from the physical endpoint and the two
acceptance bounds distinct from each other. -/
noncomputable section
namespace Gap287.G41.HB.Blend
open Finset Real
open scoped Classical
set_option maxHeartbeats 2800000

def bound (v : ℝ) := exp (v^3)
def groups (v : ℝ) := (10*v)^(10^21:ℕ)
def gateCost (v : ℝ) := (50*log (bound v))^(10^18:ℕ)
def box (v : ℝ) := exp (v^(0.034:ℝ))*gateCost v
def budget (v : ℝ) := groups v*box v

variable {v V x b : ℝ} {k m l f : ℕ}

theorem room (h : Marked.Height k v) : (10:ℝ)^26 ≤ v^(0.002:ℝ) := by
  have p := zero_lt_one.trans_le h.vp
  rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos p _),log_pow,log_rpow p]
  push_cast
  nlinarith only [h.guard,h.kp,log_le_self (by norm_num : (0:ℝ) ≤ 10)]

theorem productRoom (h : Marked.Height k v) (a : ℝ) :
    10^26*v^a ≤ v^((0.002:ℝ)+a) := by
  have p := zero_lt_one.trans_le h.vp
  rw [rpow_add p]
  exact mul_le_mul_of_nonneg_right (room h) (rpow_pos_of_pos p _).le

theorem logRoom (h : Marked.Height k v) :
    log (10*v) ≤ 110*v^(0.01:ℝ) := by
  have p := zero_lt_one.trans_le h.vp
  have e := log_le_self (rpow_pos_of_pos p (0.01:ℝ)).le
  rw [log_rpow p] at e
  rw [log_mul (by norm_num) p.ne']
  linarith only [e,log_le_self (by norm_num : (0:ℝ) ≤ 10),
    one_le_rpow h.vp (by norm_num : (0:ℝ) ≤ 0.01)]

theorem gateLog (h : Marked.Height k v) :
    log (50*log (bound v)) ≤ 3*log (10*v) := by
  have vp := zero_lt_one.trans_le h.vp
  rw [bound,log_exp,← show (↑(3:ℕ):ℝ) = 3 by norm_num,← log_pow]
  apply log_le_log (by positivity)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem gate_pos (h : Marked.Height k v) : 0 < 50*log (bound v) := by
  have p := zero_lt_one.trans_le h.vp
  rw [bound,log_exp]
  positivity

theorem box_pos (h : Marked.Height k v) : 0 < box v :=
  mul_pos (exp_pos _) (pow_pos (gate_pos h) _)

theorem absorb (h : Marked.Height k v) : budget v ≤ exp (v^(0.036:ℝ)) := by
  have vp := zero_lt_one.trans_le h.vp
  have u := productRoom h 0.034
  rw [show (0.002:ℝ)+0.034=0.036 by norm_num] at u
  have e : 0 < groups v := pow_pos (by positivity) _
  have p : 0 < gateCost v := pow_pos (gate_pos h) _
  rw [budget,← log_le_log_iff (mul_pos e (box_pos h)) (exp_pos _),log_exp,
    log_mul e.ne' (box_pos h).ne',box,log_mul (exp_pos _).ne' p.ne',log_exp,
    gateCost,groups,log_pow,log_pow]
  push_cast
  linarith only [u,gateLog h,logRoom h,
    rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.01:ℝ) ≤ 0.034),
    rpow_nonneg vp.le (0.034:ℝ)]

theorem loss (h : Marked.Height k v) : budget v ≤ Smooth.loss v := by
  apply (absorb h).trans
  apply exp_le_exp.mpr
  apply (rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.036:ℝ) ≤ 0.038)).trans
  linarith only [Double.Rates.smallPower (Dilated.basicHeight h),h.vp]

theorem bound_large (h : Marked.Height k v) : 10^30 ≤ bound v := by
  rw [bound,← log_le_log_iff (by norm_num) (exp_pos _),log_pow,log_exp]
  push_cast
  linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 10),Double.Rates.size (Dilated.basicHeight h),
    le_self_pow₀ h.vp (by decide : (3:ℕ) ≠ 0)]

theorem bound_endpoint (h : Marked.Height k (log x)) (xp : 0 < x) :
    x+1 ≤ bound (log x) := by
  have v := Double.Rates.size (Dilated.basicHeight h)
  have xo : 1 ≤ x := (one_le_exp (zero_le_one.trans h.vp)).trans_eq (exp_log xp)
  apply (show x+1 ≤ 2*x by linarith only [xo]).trans
  rw [bound,← log_le_log_iff (by positivity) (exp_pos _),log_mul (by norm_num) xp.ne',log_exp]
  have a : log x^2 ≤ log x^3 := pow_le_pow_right₀ h.vp (by decide)
  nlinarith only [v,log_two_lt_d9,a]

theorem bounded_mono {ι : Type} [Fintype ι] {tests : List (Slot.Test ι)} {N L : ℝ}
    (h : Slot.Bounded tests N) (le : N ≤ L) : Slot.Bounded tests L := by
  refine ⟨h.1,?_⟩
  intro t ht
  have e := h.2 _ ht
  cases t with
  | lt => trivial
  | ne => trivial
  | prod =>
    simp only [Slot.Test.bounded] at e ⊢
    exact ⟨e.1,e.2.1.trans le,e.2.2⟩

theorem bounded (h : Marked.Height k (log x)) (hm : m ≤ 5) (hl : l ≤ 10^12)
    (hf : 0 < f) (he : f ≤ Large.edge x) (hv : 0 < V) (hx : V ≤ log x)
    (xp : 0 < x) (hb : 0.45 ≤ b ∧ b ≤ 0.57158) (u neg : Bool) :
    Slot.Bounded (Slot.gate m l f x V b u neg) (bound (log x)) :=
  bounded_mono (Slot.gate_bounded hm hl hf he hv hx xp hb u neg) (bound_endpoint h xp)

#print axioms room
#print axioms productRoom
#print axioms logRoom
#print axioms gateLog
#print axioms gate_pos
#print axioms box_pos
#print axioms absorb
#print axioms loss
#print axioms bound_large
#print axioms bound_endpoint
#print axioms bounded_mono
#print axioms bounded
end Gap287.G41.HB.Blend
end
