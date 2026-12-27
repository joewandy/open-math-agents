import OddBands
import Cofactors

/-!
The product array fits the robust rectangle theorem. Its lower energy
bound already holds after deleting labels. All ranges below refer to the
actual integer cofactors, without multiplicities.
-/

noncomputable section
namespace Gap287.G23.OddSupport

open Finset Real Rect
open scoped Classical

def array (x : ℕ) (a : ℝ) := cofactors 1 (rows a) (columns x a)

def support (x : ℕ) (a : ℝ) := top x ∪ array x a

variable {n x p r c j : ℕ} {a b Z : ℝ}

theorem cell (s : Scale n x a b Z) (hr : r ∈ rows a) (hc : c ∈ columns x a) :
    Odd (r*c) ∧ 0.48*x < (r:ℝ)*c ∧ (r:ℝ)*c ≤ 0.9*x := by
  obtain ⟨rp,rl,ru⟩ := (mem_rows s.ap).mp hr
  obtain ⟨cp,cl,cu⟩ := (mem_columns s.ap).mp hc
  have smallr : 2 < (r:ℝ) := by linarith only [rl,s.ba,s.large]
  have smallc : 2 < (c:ℝ) := by linarith only [cl,s.column_low,s.large]
  have ro := rp.odd_of_ne_two (by exact_mod_cast smallr.ne')
  have co := cp.odd_of_ne_two (by exact_mod_cast smallc.ne')
  have := s.ap
  refine ⟨ro.mul co, ?_, ?_⟩
  · calc
      0.48*x = 20*a*(0.024*x/a) := by field_simp; ring
      _ < 20*a*c := mul_lt_mul_of_pos_left cl (by positivity)
      _ < _ := mul_lt_mul_of_pos_right rl (by linarith only [smallc])
  · calc
      _ ≤ 30*a*(0.030*x/a) := mul_le_mul ru cu (by positivity) (by positivity)
      _ = _ := by field_simp; ring

theorem array_site (s : Scale n x a b Z) (hj : j ∈ array x a) :
    Odd j ∧ 0.48*x < (j:ℝ) ∧ (j:ℝ) ≤ 0.9*x := by
  obtain ⟨⟨r,c⟩,h,rfl⟩ := mem_image.mp hj
  obtain ⟨hr,hc⟩ := mem_product.mp h
  simpa only [cofactor, one_mul, Nat.cast_mul] using cell s hr hc

theorem support_site (s : Scale n x a b Z) (hj : j ∈ support x a) :
    Odd j ∧ 0.45*x < (j:ℝ) ∧ j ≤ x := by
  rcases mem_union.mp hj with hj | hj
  · obtain ⟨pr,lo,hi⟩ := mem_top.mp hj
    have large : 2 < (j:ℝ) := by linarith only [s.xlarge,s.ba,s.large,lo]
    exact ⟨pr.odd_of_ne_two (by exact_mod_cast large.ne'),
      by linarith only [lo,Nat.cast_nonneg (α := ℝ) x],hi⟩
  · obtain ⟨odd,lo,hi⟩ := array_site s hj
    have := Nat.cast_nonneg (α := ℝ) x
    exact ⟨odd,by linarith,by exact_mod_cast (show (j:ℝ) ≤ x by linarith)⟩

theorem top_disjoint (s : Scale n x a b Z) : Disjoint (top x) (array x a) := by
  refine disjoint_left.mpr fun j h1 h2 => ?_
  linarith only [(mem_top.mp h1).2.1,(array_site s h2).2.2,Nat.cast_nonneg (α := ℝ) x]

theorem bands_disjoint (s : Scale n x a b Z) : Disjoint (rows a) (columns x a) := by
  refine disjoint_left.mpr fun j h1 h2 => ?_
  linarith only [((mem_rows s.ap).mp h1).2.1,((mem_columns s.ap).mp h2).2.2,
    s.column_high,s.wide,s.bp]

theorem row_log (s : Scale n x a b Z) : log (30*a) ≤ 1.1*b := by
  rw [log_mul (by norm_num) s.ap.ne', s.log_a]
  linarith only [log_le_self (show (0:ℝ) ≤ 30 by norm_num),s.large]

theorem row_supply (s : Scale n x a b Z) (counts : Counts x a b) (pp : 0 < p)
    (cap : p ≤ n) : log (p*(30*a)) < 3*(#(rows a):ℝ)/4 * log (20*a) := by
  have := s.ap
  rw [log_mul (by exact_mod_cast pp.ne') (by positivity)]
  have small : log p ≤ a := s.log_n ▸ log_le_log (by exact_mod_cast pp) (by exact_mod_cast cap)
  have hi : b ≤ log (20*a) := by
    rw [← s.log_a]
    exact log_le_log s.ap (by linarith)
  have low := (div_le_iff₀ s.bp).mp counts.nrow
  linarith only [s.ba, s.ap, row_log s, small, low,
    mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) #(rows a))]

theorem column_supply (s : Scale n x a b Z) (counts : Counts x a b) :
    log (30*a) < (#(columns x a):ℝ)/2 * log (2400000*b) := by
  have := s.bp
  have sq : 10000000*b ≤ (2400000*b)^2 := by
    linarith only [mul_le_mul_of_nonneg_left s.large s.bp.le,s.bp]
  have high (j) (hj : j ∈ columns x a) : log (j:ℝ) ≤ 2 * log (2400000*b) := by
    obtain ⟨pr,_,hi⟩ := (mem_columns s.ap).mp hj
    have e := log_le_log (show 0 < (j:ℝ) by exact_mod_cast pr.pos)
      ((hi.trans s.column_high).trans sq)
    rw [log_pow] at e
    norm_num at e
    exact e
  have upper := counts.weight.trans (sum_le_sum high)
  rw [sum_const, nsmul_eq_mul] at upper
  linarith only [upper, row_log s, s.bp]

theorem rectangle (s : Scale n x a b Z) (counts : Counts x a b) (hp : p ∈ tests n) :
    Rectangle p 1 (30*a) (10000000*b) (rows a) (columns x a) := by
  obtain ⟨pp,lo,cap⟩ := mem_tests.mp hp
  have := s.ap
  refine rectangle_of_logs pp.pos (by positivity) (by linarith [s.ba,s.large] : 1 ≤ 20*a)
    (by linarith [s.large] : 1 ≤ 2400000*b) (fun _ hr => (mem_rows s.ap).mp hr) ?_ ?_
      (row_supply s counts pp.pos cap) (column_supply s counts)
  · intro j hj
    obtain ⟨pr,jl,ju⟩ := (mem_columns s.ap).mp hj
    exact ⟨pr,s.column_low.trans_lt jl,ju.trans s.column_high⟩
  · intro r hr c hc
    have bounds := (cell s hr hc).2
    have xp : (x:ℝ) < p := by exact_mod_cast (s.test lo).1
    rw [one_mul]
    exact_mod_cast (show 0 < (r:ℝ)*c ∧ (r:ℝ)*c < p from
      ⟨by linarith only [bounds.1,Nat.cast_nonneg (α := ℝ) x],
       by linarith only [bounds.2,xp,Nat.cast_nonneg (α := ℝ) x]⟩)

#print axioms cell
#print axioms array_site
#print axioms support_site
#print axioms top_disjoint
#print axioms bands_disjoint
#print axioms row_log
#print axioms row_supply
#print axioms column_supply
#print axioms rectangle
end Gap287.G23.OddSupport
end
