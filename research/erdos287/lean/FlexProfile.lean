import FlexBias
import OddScale

/-!
Parameters of the flexible inner support. All constants, floors and
ceilings are exact. The multiplier scale u can be any real in [1,b].
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real Rect OddSupport
open scoped Classical

structure Profile (n x : ℕ) (a b u Z : ℝ) : Prop where
  basic : Scale n ⌈100000000*a*b⌉₊ a b (a/(10^20*b^3))
  base : 1 ≤ u
  ub : u ≤ b
  lower : 10^23*u^2*a*b ≤ x
  upper : (x:ℝ) ≤ 11*10^22*u^2*a*b
  threshold : Z = a/(10^70*u^6*b^3)

variable {n x p : ℕ} {a b u Z : ℝ}

theorem profile (hn : log n = a) (ha : log a = b) (large : 300 ≤ b) (base : 1 ≤ u)
    (ub : u ≤ b) :
    Profile n ⌈10^23*u^2*a*b⌉₊ a b u (a/(10^70*u^6*b^3)) := by
  have basic := make_scale hn ha large
  have := basic.ap
  have := basic.bp
  have unit : 1 ≤ u^2*a*b :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ base) (by linarith [basic.ba]))
      (by linarith)
  refine ⟨basic,base,ub,Nat.le_ceil _,?_,rfl⟩
  have up := Nat.ceil_lt_add_one (show 0 ≤ 10^23*u^2*a*b by positivity)
  linarith only [unit,up]

theorem Profile.up (s : Profile n x a b u Z) : 0 < u := by linarith only [s.base]

theorem Profile.xp (s : Profile n x a b u Z) : 0 < x := by
  have := s.up
  have := s.basic.ap
  have := s.basic.bp
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) s.lower)

theorem Profile.zp (s : Profile n x a b u Z) : 0 < Z := by
  rw [s.threshold]
  have := s.up
  have := s.basic.ap
  have := s.basic.bp
  positivity

theorem log_b (large : 300 ≤ b) : log b ≤ 0.02*b := by
  have bp : 0 < b := by linarith
  have small := log_le_sub_one_of_pos (show 0 < b/256 by positivity)
  rw [log_div bp.ne' (by norm_num), show (256:ℝ) = 2^8 by norm_num,log_pow] at small
  norm_num at small
  linarith only [small,large,log_two_lt_d9]

theorem small_ten : log (10:ℝ) ≤ 2.8 := by
  have h : log (10:ℝ) ≤ log ((2:ℝ)^4) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at h
  norm_num at h
  linarith only [h,log_two_lt_d9]

theorem Profile.growth (s : Profile n x a b u Z) : 10^73*u^6*b^4 ≤ a := by
  have := s.up
  have := s.basic.bp
  apply (log_le_log_iff (by positivity) s.basic.ap).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,s.basic.log_a]
  norm_num
  linarith only [small_ten,s.basic.large,log_b s.basic.large,log_le_log s.up s.ub]

theorem Profile.wide (s : Profile n x a b u Z) : 10^23*u^2*b ≤ a := by
  have bu := le_self_pow₀ (show 1 ≤ b by linarith [s.basic.large]) (show (4:ℕ) ≠ 0 by decide)
  have upp := pow_le_pow_right₀ s.base (show (2:ℕ) ≤ 6 by decide)
  have cmp := mul_le_mul upp bu s.basic.bp.le (by positivity)
  linarith only [s.growth,cmp,s.basic.ap]

theorem Profile.xlarge (s : Profile n x a b u Z) : 1000*a ≤ x := by
  have bb : 1 ≤ u^2*b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ s.base)
    (by linarith [s.basic.large])
  linarith only [s.lower,mul_le_mul_of_nonneg_right bb s.basic.ap.le,s.basic.ap]

theorem Profile.zlarge (s : Profile n x a b u Z) : 1000*b ≤ Z := by
  have := s.up
  have := s.basic.bp
  rw [s.threshold,le_div_iff₀ (by positivity)]
  linarith only [s.growth]

theorem Profile.log_x (s : Profile n x a b u Z) : log x < 1.25*b := by
  have := s.up
  have := s.basic.ap
  have := s.basic.bp
  have h := log_le_log (by exact_mod_cast s.xp) s.upper
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow u,s.basic.log_a] at h
  have c : log (11*10^22:ℝ) ≤ log ((2:ℝ)^77) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at c
  norm_num at c h
  linarith only [s.basic.large,log_b s.basic.large,log_le_log s.up s.ub,c,h,log_two_lt_d9]

theorem Profile.test (s : Profile n x a b u Z) (hi : 0.9*(n:ℝ) < p) :
    x < p ∧ 2*a/3 ≤ log p := by
  have pp : 0 < (p:ℝ) := by linarith [s.basic.np]
  have lh := (s.basic.test hi).2
  have l : log x < log p := by linarith only [s.log_x,s.basic.wide,lh,s.basic.bp]
  exact ⟨by exact_mod_cast (log_lt_log_iff (by exact_mod_cast s.xp) pp).mp l,lh⟩

theorem Profile.tail (s : Profile n x a b u Z) : 10^25*u^2*b*a^90 ≤ exp (Z/2) := by
  have := s.up
  have := s.basic.ap
  have := s.basic.bp
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,s.basic.log_a]
  norm_num
  linarith only [small_ten,s.basic.large,log_b s.basic.large,log_le_log s.up s.ub,s.zlarge]

theorem Profile.budget (s : Profile n x a b u Z) :
    2*(1 + 3*n*x/a) ≤ 10^25*(n:ℝ)*u^2*b := by
  have cost : 3*n*x/a ≤ 33*10^22*(n:ℝ)*u^2*b := by
    rw [div_le_iff₀ s.basic.ap]
    linarith only [mul_le_mul_of_nonneg_left s.upper s.basic.np.le]
  have n1 : 1 ≤ (n:ℝ) :=
    ((log_pos_iff s.basic.np.le).mp (by rw [s.basic.log_n]; exact s.basic.ap)).le
  have nb : 1 ≤ (n:ℝ)*u^2*b :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le n1 (one_le_pow₀ s.base))
      (by linarith [s.basic.large])
  linarith only [cost,nb]

theorem Profile.rare (s : Profile n x a b u Z) {q : ℝ} (qn : 0 ≤ q)
    (bound : q * exp (Z/2) ≤ 2*(1 + 3*n*x/a)) : q ≤ n / a^90 := by
  have := s.basic.ap
  have := s.basic.bp
  have := s.up
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (10:ℝ)^25*u^2*b by positivity)
  linarith only [mul_le_mul_of_nonneg_left s.tail qn,bound,s.budget]

#print axioms profile
#print axioms Profile.up
#print axioms Profile.xp
#print axioms Profile.zp
#print axioms log_b
#print axioms small_ten
#print axioms Profile.growth
#print axioms Profile.wide
#print axioms Profile.xlarge
#print axioms Profile.zlarge
#print axioms Profile.log_x
#print axioms Profile.test
#print axioms Profile.tail
#print axioms Profile.budget
#print axioms Profile.rare
end Gap287.G23.Flex
end
