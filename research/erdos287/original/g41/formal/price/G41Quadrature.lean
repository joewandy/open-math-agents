import G41Grid
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Product logarithmic measure on the actual labelled twentieths.
A coordinate in [i,i+1] represents α=x/1360, and dx/x=dα/α. -/
noncomputable section
namespace Gap287.G41.Price
open Real Set MeasureTheory
set_option maxHeartbeats 3000000

/-- Use a continuous extension of 1/x outside the range of integration. -/
def run : List ℕ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, z => f z
  | i::ys, f, z => ∫ t in (i:ℝ)..i+1, run ys f (z+t) / max t 1

theorem runStep {i : ℕ} (hi : 0 < i) (ys : List ℕ) (f : ℝ → ℝ) (z : ℝ) :
    run (i::ys) f z = ∫ t in (i:ℝ)..i+1, run ys f (z+t) / t := by
  have ip : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  rw [run]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by linarith : (i:ℝ) ≤ i+1)] at ht
  simp only [max_eq_left (ip.trans ht.1)]

theorem runContinuous (ys : List ℕ) {f : ℝ → ℝ} (c : Continuous f) :
    Continuous (run ys f) := by
  induction ys with
  | nil => exact c
  | cons i ys ih =>
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z t => run ys f (z+t) / max t 1) (by
        fun_prop (disch := intro x; exact (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'))
      _ _

private lemma integ (ys : List ℕ) {f : ℝ → ℝ} (c : Continuous f) (z a b : ℝ) :
    IntervalIntegrable (fun t => run ys f (z+t) / max t 1) MeasureTheory.volume a b := by
  apply Continuous.intervalIntegrable
  have h := runContinuous ys c
  fun_prop (disch := intro x; exact (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne')

theorem runMono (ys : List ℕ) {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (z : ℝ) (h : ∀ x : ℝ, z+ys.sum ≤ x → x ≤ z+ys.sum+ys.length → f x ≤ g x) :
    run ys f z ≤ run ys g z := by
  induction ys generalizing z with
  | nil =>
    exact h z (by simp) (by simp)
  | cons i ys ih =>
    rw [run,run]
    apply intervalIntegral.integral_mono_on (by linarith) (integ ys cf z _ _) (integ ys cg z _ _)
    intro t ht
    apply div_le_div_of_nonneg_right _ (zero_le_one.trans (le_max_right _ _))
    apply ih
    intro x xl xu
    simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at h
    exact h x (by linarith [ht.1]) (by linarith [ht.2])

def first : List ℕ → ℝ
  | [] => 0
  | i::ys => logMass ys + logRatio i * first ys

private lemma integralAffine {i : ℕ} (hi : 0 < i) (a b : ℝ) :
    (∫ t in (i:ℝ)..i+1, (a+b*t)/t) = a*logRatio i+b := by
  have ip : 0 < (i:ℝ) := by exact_mod_cast hi
  have inn : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc (i:ℝ) (i+1)) := by
    apply continuousOn_id.inv₀
    intro x hx
    rw [uIcc_of_le (by linarith : (i:ℝ) ≤ i+1)] at hx
    exact (ip.trans_le hx.1).ne'
  have eq : (∫ t in (i:ℝ)..i+1, (a+b*t)/t) = ∫ t in (i:ℝ)..i+1, a*t⁻¹+b := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : (i:ℝ) ≤ i+1)] at ht
    have tp : 0 < t := ip.trans_le ht.1
    field_simp
  rw [eq,intervalIntegral.integral_add (inn.intervalIntegrable.const_mul a)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      integral_inv_of_pos ip (by linarith),intervalIntegral.integral_const]
  simp [logRatio]

theorem affine {ys : List ℕ} (v : Valid ys) (a b z : ℝ) :
    run ys (fun x => a+b*x) z = logMass ys * (a+b*z) + b*first ys := by
  induction ys generalizing z with
  | nil => simp [run,logMass,first]
  | cons i ys ih =>
    have ip := v i (.head _)
    have vt : Valid ys := fun j hj => v j (.tail _ hj)
    let A := logMass ys * (a+b*z) + b*first ys
    let B := b*logMass ys
    have e (t : ℝ) : run ys (fun x => a+b*x) (z+t) = A+B*t := by
      rw [ih vt]
      unfold A B
      ring
    rw [runStep ip]
    simp only [e]
    rw [integralAffine ip]
    simp only [A,B,logMass,List.map_cons,List.prod_cons,first]
    ring

private lemma telescope {i : ℕ} (hi : 0 < i) (k : ℕ) :
    sumR (List.range k) (fun j => logRatio (i+j)) =
      log ((i:ℝ)+k) - log i := by
  have ip : 0 < (i:ℝ) := by exact_mod_cast hi
  induction k with
  | zero => simp [sumR]
  | succ k ih =>
    rw [sumR,List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton]
    unfold sumR at ih
    rw [ih,logRatio,log_div (by positivity) (by positivity)]
    push_cast
    rw [← add_assoc]
    ring

theorem splitMass {i m : ℕ} (hi : 0 < i) (hm : 0 < m) :
    sumR (List.range m) (fun j => logRatio (m*i+j)) = logRatio i := by
  have ip : 0 < (i:ℝ) := by exact_mod_cast hi
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [telescope (Nat.mul_pos hm hi),← log_div (by positivity) (by positivity),logRatio]
  push_cast
  congr 1
  field_simp

theorem partitionMass {xs : List ℕ} {m : ℕ} (v : Valid xs) (hm : 0 < m) :
    sumR (grid m xs) logMass = logMass xs := by
  induction xs with
  | nil => exact gridEmpty _ _
  | cons i xs ih =>
    have ip := v i (.head _)
    have vt : Valid xs := fun j hj => v j (.tail _ hj)
    rw [byLabel]
    have e (j : ℕ) : sumR (grid m xs) (fun y => logMass ((m*i+j)::y)) =
        logRatio (m*i+j) * logMass xs := by
      exact (sumLeft _ logMass (logRatio (m*i+j))).trans (congrArg (_ * ·) (ih vt))
    simp only [e]
    rw [sumMul,splitMass ip hm]
    rfl

def midpoint (m : ℕ) (x : List ℕ) :=
  (m:ℝ)*((x.sum:ℝ)+(x.length:ℝ)/2)

theorem centroid {xs : List ℕ} {m : ℕ} (v : Valid xs) (hm : 0 < m) :
    sumR (grid m xs) first ≤ logMass xs * midpoint m xs := by
  induction xs with
  | nil => simp [gridEmpty,first,midpoint]
  | cons i xs ih =>
    have ip := v i (.head _)
    have vt : Valid xs := fun j hj => v j (.tail _ hj)
    rw [byLabel]
    simp only [first,sumAdd,sumLeft,partitionMass vt hm]
    rw [sumConst,List.length_range,sumMul,splitMass ip hm]
    have u := mul_le_mul_of_nonneg_left (ih vt) (logNonneg i ip)
    have r := mul_le_mul_of_nonneg_left (mean i ip)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (boxNonneg vt))
    have eq : logMass (i::xs) = logRatio i * logMass xs := rfl
    rw [eq]
    simp only [midpoint,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at u ⊢
    linarith only [u,r]

/-- Sum over the original subpieces with their separate integrands before
using the mean on the containing box. A change of paid level between
subpieces is allowed. -/
theorem affineUpper {m : ℕ} {xs : List ℕ} (hm : 0 < m) (v : Valid xs)
    (F : List ℕ → ℝ → ℝ) (cont : ∀ y, Continuous (F y))
    (a b : ℝ) (bp : 0 ≤ b)
    (major : ∀ y ∈ grid m xs, ∀ z : ℝ, (m:ℝ)*xs.sum ≤ z →
        z ≤ (m:ℝ)*((xs.sum:ℝ)+xs.length) → F y z ≤ a+b*z) :
    sumR (grid m xs) (fun y => run y (F y) 0) ≤ logMass xs*(a+b*midpoint m xs) := by
  have each (y) (hy : y ∈ grid m xs) :
      run y (F y) 0 ≤ logMass y*a + first y*b := by
    have h : run y (F y) 0 ≤ run y (fun z => a+b*z) 0 := by
      apply runMono y (cont y) (by fun_prop)
      intro z l u
      obtain ⟨_,lo,hi⟩ := gridBounds hy
      have lo' : (m:ℝ)*xs.sum ≤ y.sum := by exact_mod_cast lo
      have hi' : (y.sum:ℝ)+y.length ≤ (m:ℝ)*((xs.sum:ℝ)+xs.length) := by exact_mod_cast hi
      exact major y hy z (by linarith) (by linarith)
    rw [affine (gridValid hm v hy)] at h
    simpa [mul_comm b] using h
  apply le_trans (sumLe each)
  rw [sumAdd,sumMul,sumMul,partitionMass v hm]
  linarith only [mul_le_mul_of_nonneg_right (centroid v hm) bp]

#print axioms runStep
#print axioms runContinuous
#print axioms runMono
#print axioms affine
#print axioms splitMass
#print axioms partitionMass
#print axioms centroid
#print axioms affineUpper
end Gap287.G41.Price
