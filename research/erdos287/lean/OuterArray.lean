import OuterRectangle
import OuterBands

/-!
Dimension and product bounds for the third bank. Its columns use the
primes in the upper window of the flexible inner construction.
-/

noncomputable section
namespace Gap287.G23.Outer

open Finset Real Rect Flex Five
open scoped Classical

def top (L u : ℝ) := OddSupport.upper (X L u)

variable {A : Finset ℕ} {L u : ℝ} {p j : ℕ} (s : Five.Scale L u)

include s

theorem top_large : 10^17*a L ≤ #(top L u) := by
  refine le_trans ?_ (standard s).upper_count
  linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ s.min (n := 2)) s.ap.le]

theorem row_log : log (218*L) ≤ a L := by
  have := s.lp
  apply log_le_log (by positivity)
  exact le_trans (by linarith only [s.lp] : 218*L ≤ 220*L) (Nat.le_ceil _)

theorem a_small : a L ≤ L := by
  linarith only [s.leads,mul_le_mul_of_nonneg_right s.large s.ep.le,s.large,s.a_high]

theorem top_info (big : bound L u < p) (hj : j ∈ top L u) :
    j.Prime ∧ (j:ℝ) ≤ width L u ∧ j < p := by
  obtain ⟨pr,_,hi⟩ := OddSupport.mem_upper.mp hj
  have high : (j:ℝ) ≤ width L u := Nat.cast_le.mpr hi
  exact ⟨pr,high,by exact_mod_cast ((high.trans (limit_times s)).trans_lt big)⟩

theorem row_product (pp : p.Prime) (lg : log p ≤ L) (bank : Bank L p A)
    {G : Finset ℕ} (sub : G ⊆ A) (many : 3*#A < 4*#G) :
    p*(218*L) < ((∏ r ∈ G, r : ℕ):ℝ) := by
  have lp := s.lp
  have np := Nat.cast_pos (α := ℝ) |>.mpr pp.pos
  refine large_product (by positivity) lp (fun i hi => ?_) ?_
  · have row := (row_info s (bank.1 (sub hi))).2.1
    linarith only [lp,row]
  · have cmp : 3*(#A:ℝ) < 4*#G := by exact_mod_cast many
    rw [log_mul np.ne' (by positivity)]
    change _ < _ * ell L
    linarith only [(div_le_iff₀ s.ep).mp bank.2,mul_lt_mul_of_pos_right cmp s.ep,
      lg,row_log s,a_small s,lp]

theorem column_product {J : Finset ℕ} (sub : J ⊆ top L u) (many : #(top L u) < 2*#J) :
    218*L ≤ ((∏ j ∈ J, j : ℕ):ℝ) := by
  have lp := s.lp
  apply le_of_lt
  refine large_product (by positivity) (exp_pos 1) (fun i hi => ?_) ?_
  · have low := (OddSupport.mem_upper.mp (sub hi)).2.1
    linarith only [low,(standard s).xlarge,s.a_low,s.large,exp_one_lt_d9]
  · have cmp : (#(top L u):ℝ) < 2*#J := by exact_mod_cast many
    rw [log_exp]
    linarith only [cmp,top_large s,row_log s,s.ap]

theorem outer_array (pp : p.Prime) (big : bound L u < p) (lg : log p ≤ L)
    (bank : Bank L p A) : ArrayData p (218*L) (width L u) A (top L u) := by
  refine ⟨?_,fun _ hj => top_info s big hj,fun _ sub many =>
    row_product s pp lg bank sub many,fun _ sub many => column_product s sub many⟩
  intro r hr
  obtain ⟨pr,_,hi,diff,_⟩ := row_info s (bank.1 hr)
  exact ⟨pr,hi,diff⟩

#print axioms top_large
#print axioms row_log
#print axioms a_small
#print axioms top_info
#print axioms row_product
#print axioms column_product
#print axioms outer_array
end Gap287.G23.Outer
end
