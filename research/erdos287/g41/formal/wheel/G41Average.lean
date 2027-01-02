import G41Harmonic

/-! Weighted harmonic sums by finite partial summation. Control the
discrepancy between consecutive jumps with no differentiability premise. -/
noncomputable section
namespace Gap287.G41.Average
open Finset Real Wheel
set_option maxHeartbeats 2000000

structure Weight (f F : ℝ → ℝ) : Prop where
  start : f 0 = 1
  zero : F 0 = 0
  pos : ∀ {x}, 0 ≤ x → 0 ≤ f x
  mono : ∀ {x y}, 0 ≤ x → x ≤ y → f y ≤ f x
  integral : ∀ {x y}, 0 ≤ x → x ≤ y →
    (y-x)*f y ≤ F y - F x ∧ F y - F x ≤ (y-x)*f x

variable {f F : ℝ → ℝ} {P : Finset ℕ} {N : ℕ} {u v A B w C : ℝ}

def remainder (f F : ℝ → ℝ) (w A B t : ℝ) :=
  (B-w*F t) - (A-w*t)*f t

theorem step (h : Weight f F) (hu : 0 ≤ u) (uv : u ≤ v)
    (hw : 0 ≤ w) (ha : |A-w*u| ≤ C) (hb : |A-w*v| ≤ C)
    (prior : |remainder f F w A B u| ≤ C*(1-f u)) :
    |remainder f F w A B v| ≤ C*(1-f v) := by
  obtain ⟨l,r⟩ := h.integral hu uv
  have m := sub_nonneg.mpr (h.mono hu uv)
  unfold remainder at *
  rw [abs_le]
  constructor
  · linear_combination (abs_le.mp prior).1 + mul_le_mul_of_nonneg_left r hw +
      mul_le_mul_of_nonneg_right (abs_le.mp hb).1 m
  · linear_combination (abs_le.mp prior).2 + mul_le_mul_of_nonneg_left l hw +
      mul_le_mul_of_nonneg_right (abs_le.mp ha).2 m

def total (P : Finset ℕ) (f : ℝ → ℝ) (N : ℕ) :=
  ∑ m ∈ base P N, f (log (m:ℝ)) / (m:ℝ)

def sumH (P : Finset ℕ) (N : ℕ) := ∑ m ∈ base P N, 1/(m:ℝ)

theorem atJump (hp : valid P) (hn : 1 ≤ N) :
    |sumH P N - density P*log (N:ℝ)| ≤ cost P := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  have h := discrepancy hp (log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn))
  simpa only [H,Wheel.segment,exp_log n,Nat.floor_natCast,sumH] using h

theorem betweenJumps (hp : valid P) (hn : 1 ≤ N)
    (l : log (N:ℝ) ≤ v) (r : v ≤ log ((N:ℝ)+1)) :
    |sumH P N - density P*v| ≤ cost P + 1 := by
  have a : (1:ℝ) ≤ N := by exact_mod_cast hn
  have d := log_le_sub_one_of_pos (show 0 < ((N:ℝ)+1)/N by positivity)
  rw [log_div (by positivity) (by positivity)] at d
  have inc : ((N:ℝ)+1)/N ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨lo,hi⟩ := abs_le.mp (atJump hp hn)
  obtain ⟨dp,du⟩ := Wheel.between hp
  have d1 : 0 ≤ density P * (v-log (N:ℝ)) := mul_nonneg dp.le (by linarith)
  have d2 := mul_le_one₀ du (by linarith : 0 ≤ v-log (N:ℝ))
    (by linarith : v-log (N:ℝ) ≤ 1)
  rw [abs_le]
  constructor <;> linarith

theorem jump (P : Finset ℕ) (f F : ℝ → ℝ) (w : ℝ) (n : ℕ) :
    remainder f F w (sumH P (n+1)) (total P f (n+1)) (log ((n:ℝ)+1)) =
    remainder f F w (sumH P n) (total P f n) (log ((n:ℝ)+1)) := by
  unfold remainder sumH total base
  rw [show Icc 1 (n+1) = insert (n+1) (Icc 1 n) from by
    ext m; simp only [mem_Icc,mem_insert]; omega,filter_insert]
  split
  · simp only [sum_insert (show n+1 ∉ (Icc 1 n).filter (fun m => m.Coprime (modulus P)) by
      simp),Nat.cast_add,Nat.cast_one]
    ring
  · rfl

theorem through (hp : valid P) (h : Weight f F) (hn : 1 ≤ N) :
    |remainder f F (density P) (sumH P N) (total P f N) (log (N:ℝ))| ≤
    (cost P+1)*(1-f (log (N:ℝ))) := by
  induction N,hn using Nat.le_induction with
  | base =>
    rw [Nat.cast_one,log_one]
    simp [remainder,total,sumH,base,filter_singleton,h.zero,h.start]
  | succ n hn ih =>
    have ln := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
    have cmp : log (n:ℝ) ≤ log ((n:ℝ)+1) :=
      log_le_log (by exact_mod_cast hn) (by linarith)
    rw [Nat.cast_add,Nat.cast_one,jump]
    exact step h ln cmp (Wheel.between hp).1.le
      ((atJump hp hn).trans (by linarith)) (betweenJumps hp hn cmp le_rfl) ih

theorem summation (hp : valid P) (h : Weight f F) (hv : 0 ≤ v) :
    |total P f ⌊exp v⌋₊ - density P*F v| ≤ cost P + 1 := by
  let n := ⌊exp v⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using one_le_exp_iff.mpr hv)
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have ln := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have lo := (log_le_iff_le_exp pn).mpr (Nat.floor_le (exp_pos v).le)
  have hi : v ≤ log ((n:ℝ)+1) :=
    (le_log_iff_exp_le (by positivity)).mpr (Nat.lt_floor_add_one _).le
  have d := betweenJumps hp hn lo hi
  have e := step h ln lo (Wheel.between hp).1.le
    ((atJump hp hn).trans (by linarith)) d (through hp h hn)
  unfold remainder at e
  change |total P f n - density P*F v| ≤ _
  rw [abs_le]
  constructor
  · linear_combination (abs_le.mp e).1 + mul_le_mul_of_nonneg_right (abs_le.mp d).1 (h.pos hv)
  · linear_combination (abs_le.mp e).2 + mul_le_mul_of_nonneg_right (abs_le.mp d).2 (h.pos hv)

variable {h : ℝ}
def kernel (h t : ℝ) := 1/(1+t/h)

theorem kr (hp : 0 < h) {x : ℝ} (hx : 0 ≤ x) :
    kernel h x = h/(h+x) := by
  unfold kernel
  field_simp

theorem kp (hp : 0 < h) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ kernel h x := by
  rw [kr hp hx]
  positivity

theorem km (hp : 0 < h) {x y : ℝ} (hx : 0 ≤ x) (xy : x ≤ y) :
    kernel h y ≤ kernel h x := by
  rw [kr hp hx,kr hp (hx.trans xy)]
  exact div_le_div_of_nonneg_left hp.le (by positivity) (by linarith)

theorem first (hp : 0 < h) : Weight (kernel h) (fun t => h*log (1+t/h)) := by
  refine ⟨by simp [kernel],by simp,kp hp,km hp,?_⟩
  intro x y hx xy
  have hy := hx.trans xy
  have tx : 0 < 1+x/h := by positivity
  have ty : 0 < 1+y/h := by positivity
  have a := log_le_sub_one_of_pos (div_pos tx ty)
  have b := log_le_sub_one_of_pos (div_pos ty tx)
  rw [log_div tx.ne' ty.ne'] at a
  rw [log_div ty.ne' tx.ne'] at b
  have p : (1+x/h)/(1+y/h)-1 = (x-y)/(h+y) := by field_simp; ring
  have q : (1+y/h)/(1+x/h)-1 = (y-x)/(h+x) := by field_simp; ring
  rw [p] at a
  rw [q] at b
  rw [kr hp hx, kr hp hy]
  constructor
  · have e : (y-x)*(h/(h+y)) = -h*((x-y)/(h+y)) := by ring
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left a hp.le]
  · have e : (y-x)*(h/(h+x)) = h*((y-x)/(h+x)) := by ring
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left b hp.le]

theorem second (hp : 0 < h) :
    Weight (fun t => (kernel h t)^2) (fun t => h*(t/(t+h))) := by
  refine ⟨by simp [kernel],by simp,fun _ => sq_nonneg _,?_,?_⟩
  · intro x y hx xy
    exact pow_le_pow_left₀ (kp hp (hx.trans xy)) (km hp hx xy) _
  intro x y hx xy
  have hy := hx.trans xy
  have a := kp hp hx
  have b := kp hp hy
  have c := km hp hx xy
  have formula : h*(y/(y+h)) - h*(x/(x+h)) = (y-x)*(kernel h x * kernel h y) := by
    rw [kr hp hx,kr hp hy]
    field_simp
    ring
  rw [formula,sq,sq]
  exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c b) (sub_nonneg.mpr xy),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c a) (sub_nonneg.mpr xy)⟩

#print axioms step
#print axioms atJump
#print axioms betweenJumps
#print axioms jump
#print axioms through
#print axioms summation
#print axioms kr
#print axioms kp
#print axioms km
#print axioms first
#print axioms second
end Gap287.G41.Average
