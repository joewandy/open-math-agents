import FlexCells
import FiveTolerance

/-!
The outer loss budget agrees exactly with the integer bound in the
inner lemma. A generous factorial denominator can be paid for using
the pointwise Fourier energy of the outer array.
-/

noncomputable section
namespace Gap287.G23.Outer

open Finset Real Rect Flex Five
open scoped Classical

def N (L : ℝ) := ⌈220*L⌉₊
def X (L u : ℝ) := ⌈10^23*u^2*a L*b L⌉₊
def Z (L u : ℝ) := a L / (10^70*u^6*(b L)^3)
def bound (L u : ℝ) := limit u * width L u
def depth (L u : ℝ) := 2*bound L u ^ 2
def K (L u : ℝ) := ⌊bound L u⌋₊

abbrev Family (L u : ℝ) := Frame (N L) (X L u) (a L) (b L) u (Z L u)

variable {L u : ℝ} (s : Five.Scale L u)

theorem loss_eq (L u : ℝ) : loss L u = ⌊Z L u / 100⌋₊ := by
  unfold loss Z
  congr 1
  ring

include s

theorem standard : Profile (N L) (X L u) (a L) (b L) u (Z L u) :=
  profile rfl rfl s.b_low s.min s.max

theorem limit_large : 1 ≤ limit u := by unfold limit; linarith only [s.min]

theorem limit_times : width L u ≤ bound L u :=
  le_mul_of_one_le_left s.width_pos.le (limit_large s)

theorem bound_pos : 0 < bound L u := s.width_pos.trans_le (limit_times s)

theorem depth_pos : 0 < depth L u :=
  mul_pos (by norm_num) (sq_pos_of_pos (bound_pos s))

theorem K_small {r : ℕ} (low : bound L u < r) : K L u < r :=
  (Nat.floor_lt (bound_pos s).le).mpr low

theorem room : bound L u ≤ L := by
  apply (log_le_log_iff (bound_pos s) s.lp).mp
  change _ ≤ ell L
  have h : log (bound L u) ≤ 96 + 5*b L := s.log_multiplier
  linarith only [h,s.large,s.b_high]

theorem phase_room : 256*ell L*bound L u^4 ≤ L := by
  have := s.ep
  have := bound_pos s
  apply (log_le_log_iff (by positivity) s.lp).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) s.ep.ne']
  have small : log 256 ≤ 6 := (log_le_log (by norm_num) (by norm_num : (256:ℝ) ≤ 300)).trans
    log_three_hundred
  have low : log (ell L) ≤ b L := log_le_log s.ep s.a_low
  have top : log (bound L u) ≤ 96+5*b L := s.log_multiplier
  norm_num only [Nat.cast_ofNat]
  change _ ≤ ell L
  linarith only [small,low,top,s.large,s.b_high]

theorem factorial_log : log ((K L u).factorial:ℝ) ≤ bound L u ^ 2 := by
  have pp : (0:ℝ) < (K L u).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have cmp := log_le_log pp (show ((K L u).factorial:ℝ) ≤ (K L u:ℝ)^(K L u) by
    exact_mod_cast Nat.factorial_le_pow _)
  rw [log_pow] at cmp
  have small : (K L u:ℝ) ≤ bound L u := Nat.floor_le (bound_pos s).le
  exact cmp.trans ((mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans
    (by rw [← sq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) small _))

theorem wave_room {c : ℕ} (cap : c ≤ N L * X L u) :
    log ((K L u).factorial*(c:ℝ)+1) ≤ depth L u := by
  have hk : 1 ≤ ((K L u).factorial:ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
  have hn : 1 ≤ (N L:ℝ) := Nat.one_le_cast.mpr (Nat.cast_pos.mp (standard s).basic.np)
  have hx : 1 ≤ (X L u:ℝ) := s.width_one
  have small := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr cap)
    (Nat.cast_nonneg (α := ℝ) (K L u).factorial)
  rw [Nat.cast_mul] at small
  have base := one_le_mul_of_one_le_of_one_le hk (one_le_mul_of_one_le_of_one_le hn hx)
  have ub : ((K L u).factorial:ℝ)*c+1 ≤ 2*((K L u).factorial*((N L:ℝ)*X L u)) := by
    linarith only [small,base]
  have np : 0 < (N L:ℝ) := (standard s).basic.np
  have xp : 0 < (X L u:ℝ) := s.width_pos
  have fp : (0:ℝ) < (K L u).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have lg := log_le_log (by positivity) ub
  rw [log_mul (by norm_num) (by positivity),log_mul fp.ne' (by positivity),log_mul np.ne' xp.ne'] at lg
  have four : 4 ≤ bound L u := by
    linarith only [limit_times s,(standard s).xlarge,s.large,s.a_low,
      show width L u = (X L u:ℝ) from rfl]
  have add : a L + log (X L u) + log 2 ≤ 4*bound L u := by
    linarith only [(standard s).xlarge,limit_times s,s.ap,log_two_lt_d9,log_le_self xp.le,
      show width L u = (X L u:ℝ) from rfl,hx]
  unfold depth
  linarith only [lg,factorial_log s,add,show log (N L) = a L from rfl,
    mul_le_mul_of_nonneg_right four (bound_pos s).le]

#print axioms loss_eq
#print axioms standard
#print axioms limit_large
#print axioms limit_times
#print axioms bound_pos
#print axioms depth_pos
#print axioms K_small
#print axioms room
#print axioms phase_room
#print axioms factorial_log
#print axioms wave_room
end Gap287.G23.Outer
end
