import OddResult

/-!
Reduction of all supply hypotheses to six evaluations of the explicit
theta estimate in the paper. The estimate itself remains an input.
-/

noncomputable section
namespace Gap287.G23.OddSupport

open Finset Real Rect
open scoped Classical

def estimate (z : ℝ) : Prop := |Chebyshev.theta z - z| ≤ z/(2*log z)

structure Endpoints (x : ℕ) (a : ℝ) : Prop where
  row₁ : estimate (20*a)
  row₂ : estimate (30*a)
  col₁ : estimate (0.024*x/a)
  col₂ : estimate (0.030*x/a)
  top₁ : estimate (0.91*x)
  top₂ : estimate x

variable {n x : ℕ} {a b Z l u c : ℝ}

theorem band_weight (ord : l ≤ u) :
    ∑ j ∈ band l u, log (j:ℝ) = Chebyshev.theta u - Chebyshev.theta l := by
  rw [band, sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono ord)),
    Chebyshev.theta_eq_theta_coe_floor u, Chebyshev.theta_eq_sum_primesLE_log,
    Chebyshev.theta_eq_theta_coe_floor l, Chebyshev.theta_eq_sum_primesLE_log]

theorem band_lower (lp : 0 < l) (ord : l ≤ u) (cp : 0 < c) (big : c ≤ 2*log l)
    (el : estimate l) (eu : estimate u) :
    u - l - (u+l)/c ≤ ∑ j ∈ band l u, log (j:ℝ) := by
  rw [band_weight ord, add_div]
  have hi : c ≤ 2*log u := by linarith only [big, log_le_log lp ord]
  have low : |Chebyshev.theta l - l| ≤ l/c :=
    le_trans el (div_le_div_of_nonneg_left lp.le cp big)
  have high : |Chebyshev.theta u - u| ≤ u/c :=
    le_trans eu (div_le_div_of_nonneg_left (lp.le.trans ord) cp hi)
  linarith only [(abs_le.mp high).1,(abs_le.mp low).2]

theorem band_upper (lp : 0 ≤ l) (up : 0 ≤ u) (hi : log u ≤ c) :
    ∑ j ∈ band l u, log (j:ℝ) ≤ (#(band l u):ℝ)*c := by
  calc
    _ ≤ ∑ _j ∈ band l u, c := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨pr,_,ju⟩ := (mem_band lp up).mp hj
      exact (log_le_log (by exact_mod_cast pr.pos) ju).trans hi
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem theta_rows (s : Scale n x a b Z) (e : Endpoints x a) :
    8*a/b ≤ #(rows a) := by
  have := s.ap
  have big : 100 ≤ 2*log (20*a) := by
    have cmp := log_le_log s.ap (show a ≤ 20*a by linarith)
    linarith only [cmp,s.log_a,s.large]
  have low := band_lower (by positivity) (by linarith) (by norm_num) big e.row₁ e.row₂
  have hi := band_upper (l := 20*a) (by positivity) (by positivity) (row_log s)
  rw [rows, div_le_iff₀ s.bp]
  linarith only [low,hi,s.ap]

theorem theta_top (s : Scale n x a b Z) (e : Endpoints x a) :
    0.06*x/b ≤ #(top x) := by
  have xp : 0 < (x:ℝ) := by exact_mod_cast s.xp
  have big : 100 ≤ 2*log (0.91*x) := by
    have cmp := log_le_log s.ap (show a ≤ 0.91*x by linarith [s.xlarge,s.ap])
    linarith only [cmp,s.log_a,s.large]
  have low := band_lower (by positivity) (by linarith) (by norm_num) big e.top₁ e.top₂
  have hi := band_upper (l := 0.91*x) (by positivity) xp.le s.log_x
  rw [top, div_le_iff₀ s.bp]
  linarith only [low,hi,xp]

theorem theta_columns (s : Scale n x a b Z) (e : Endpoints x a) :
    100000*b ≤ ∑ j ∈ columns x a, log (j:ℝ) := by
  have := s.ap
  have xp : 0 < (x:ℝ) := by exact_mod_cast s.xp
  have big : 40 ≤ 2*log (0.024*x/a) := by
    have cmp := log_le_log (show 0 < (2:ℝ)^29 by positivity)
      (show (2:ℝ)^29 ≤ 0.024*x/a by linarith only [s.column_low,s.large])
    rw [log_pow] at cmp
    norm_num at cmp
    linarith only [cmp,log_two_gt_d9]
  have ord : 0.024*x/a ≤ 0.030*x/a :=
    div_le_div_of_nonneg_right (by linarith) s.ap.le
  have low := band_lower (by positivity) ord (by norm_num) big e.col₁ e.col₂
  refine le_trans ?_ low
  field_simp
  linarith only [s.lower,mul_pos s.ap s.bp]

theorem theta_counts (s : Scale n x a b Z) (e : Endpoints x a) : Counts x a b :=
  ⟨theta_rows s e,theta_columns s e,theta_top s e⟩

theorem endpoints_of_estimate (s : Scale n x a b Z)
    (theta : ∀ z : ℝ, 563 ≤ z → estimate z) : Endpoints x a := by
  have := s.ap
  have xp : 0 < (x:ℝ) := by exact_mod_cast s.xp
  have ord : 0.024*x/a ≤ 0.030*x/a :=
    div_le_div_of_nonneg_right (by linarith) s.ap.le
  constructor <;> apply theta <;>
    linarith only [s.large,s.ba,s.column_low,ord,s.xlarge]

/-- Exact rounded parameters of the odd support argument. -/
theorem from_six_endpoints (n : ℕ) (large : 300 ≤ log (log n))
    (e : Endpoints ⌈100000000 * log n * log (log n)⌉₊ (log n)) :
    Conclusion n ⌈100000000 * log n * log (log n)⌉₊ (log n)
      (log n / (10^20 * log (log n)^3)) := by
  have s := make_scale (n := n) rfl rfl large
  exact odd_support s (theta_counts s e)

/-- Conditional only on the explicit estimate for Chebyshev's theta
function, used at the endpoints of the three intervals. -/
theorem odd_support_of_theta (theta : ∀ z : ℝ, 563 ≤ z → estimate z)
    (n : ℕ) (large : 300 ≤ log (log n)) :
    Conclusion n ⌈100000000 * log n * log (log n)⌉₊ (log n)
      (log n / (10^20 * log (log n)^3)) := by
  have s := make_scale (n := n) rfl rfl large
  exact from_six_endpoints n large (endpoints_of_estimate s theta)

#print axioms band_weight
#print axioms band_lower
#print axioms band_upper
#print axioms theta_rows
#print axioms theta_top
#print axioms theta_columns
#print axioms theta_counts
#print axioms endpoints_of_estimate
#print axioms from_six_endpoints
#print axioms odd_support_of_theta
end Gap287.G23.OddSupport
end
