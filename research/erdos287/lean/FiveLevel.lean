import Mathlib
import FiveCenters
import Unique

/-! Data for one active level and one prescription on short levels. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

/-- The scale hypotheses used by the geometric argument. -/
structure Level where
  N : ℕ
  p : ℕ
  d : ℕ
  e : ℕ
  u : ℝ
  L : ℝ
  x : ℝ
  A : ℝ
  prime : p.Prime
  power : d = p^(e+1)
  one : 1 ≤ u
  log_one : 1 ≤ L
  size : 1 ≤ x
  threshold : A = 10^12*u*L*x
  long : A ≤ N/(d:ℝ)
  room : 2*A ≤ d
  field : 12000000*u*x < p
  rows : 12000000*u*x ≤ 200*L

namespace Level
variable (g : Level)

def K := g.N/(g.d:ℝ)
def M := 12000000*g.u
def X := g.K/(10^9*g.u*g.L*g.x)
def lo := ⌊(1/3 - 0.01/g.u)*g.N⌋₊

theorem up : 0 < g.u := zero_lt_one.trans_le g.one
theorem lp : 0 < g.L := zero_lt_one.trans_le g.log_one
theorem xp : 0 < g.x := zero_lt_one.trans_le g.size
theorem dp : 0 < g.d := g.power.symm ▸ pow_pos g.prime.pos _
theorem dr : 0 < (g.d:ℝ) := Nat.cast_pos.mpr g.dp
theorem mp : 165 < g.M := by unfold M; linarith [g.one]
theorem p_big : 165 < g.p := by
  have bound := mul_le_mul_of_nonneg_left g.size (by linarith [g.mp] : 0 ≤ g.M)
  rw [mul_one] at bound
  exact_mod_cast (g.mp.trans_le bound).trans g.field

theorem K_min : 1000*g.u ≤ g.K := by
  refine le_trans ?_ g.long
  rw [g.threshold]
  have h := mul_le_mul_of_nonneg_left g.log_one g.up.le
  have f := mul_le_mul_of_nonneg_left g.size (mul_nonneg g.up.le g.lp.le)
  linarith only [h,f,g.up]

theorem ap : 0 < g.A := by
  rw [g.threshold]
  exact mul_pos (mul_pos (mul_pos (by norm_num) g.up) g.lp) g.xp

theorem kp : 0 < g.K := g.ap.trans_le g.long
theorem np : 0 < (g.N:ℝ) := (div_pos_iff_of_pos_right g.dr).mp g.kp
theorem K_mul : g.K*g.d = g.N := div_mul_cancel₀ _ g.dr.ne'
theorem level_bound : g.A*g.d ≤ g.N := (le_div_iff₀ g.dr).mp g.long

/-- Q q j says that the power of base q and exponent j is active. -/
def Short (Q : ℕ → ℕ → Prop) (q e : ℕ) :=
  q.Prime ∧ Q q (e+1) ∧ (g.N:ℝ) < g.A*((q^(e+1):ℕ):ℝ)

def H (Q : ℕ → ℕ → Prop) (n : ℕ) :=
  g.lo ≤ n ∧ n ≤ g.N ∧ ∃ q e, g.Short Q q e ∧ q^(e+1) ∣ n

structure Compatible (Q : ℕ → ℕ → Prop) (Z : ℕ → Prop) : Prop where
  omitted : ∀ n, Z n → g.H Q n
  cover : ∀ n, g.H Q n → g.H Q (n+1) → ¬ Z n ∨ ¬ Z (n+1)

def Clear (Q : ℕ → ℕ → Prop) (Z : ℕ → Prop) (k : ℕ) :=
  0 < k ∧ 2 ∣ k ∧ ¬ g.p ∣ k ∧ g.lo < g.d*k ∧ g.d*k < g.N ∧
  ¬ g.H Q (g.d*k) ∧ ¬ Z (g.d*k-1) ∧ ¬ Z (g.d*k+1)

def Covers (Q : ℕ → ℕ → Prop) (Z : ℕ → Prop) :=
  ∀ z : ZMod g.p, ∃ S : Finset ℕ, (∀ k ∈ S, g.Clear Q Z k) ∧
    (∑ k ∈ S, (k:ZMod g.p)⁻¹) = z

variable {g : Level} {Q : ℕ → ℕ → Prop} {q e r a n k : ℕ}

theorem Short.above (h : g.Short Q q e) : g.d < q^(e+1) := by
  have big := g.level_bound.trans_lt h.2.2
  exact_mod_cast lt_of_mul_lt_mul_left big g.ap.le

theorem Short.large (h : g.Short Q q e) : g.N < g.d*q^(e+1) := by
  have d : g.A ≤ g.d := by linarith only [g.room,g.ap]
  exact_mod_cast h.2.2.trans_le (mul_le_mul_of_nonneg_right d (Nat.cast_nonneg _))

/-- At one positive site in the interval every short witness has the same base. -/
theorem Short.common (h : g.Short Q q e) (j : g.Short Q r a)
    (pos : 0 < n) (top : n ≤ g.N) (v : q^(e+1) ∣ n) (w : r^(a+1) ∣ n) : q = r := by
  by_contra ne
  have cop := (((Nat.coprime_primes h.1 j.1).mpr ne).pow_left (e+1)).pow_right (a+1)
  have small := (Nat.le_of_dvd pos (cop.mul_dvd_of_dvd_of_dvd v w)).trans top
  exact (not_lt_of_ge small) (j.large.trans_le (Nat.mul_le_mul_right _ h.above.le))

/-- Even when a short level uses the current base, no unit index is on it. -/
theorem off_short (Q : ℕ → ℕ → Prop) (pos : 0 < k) (unit : ¬ g.p ∣ k) :
    ¬ g.H Q (g.d*k) := by
  rintro ⟨_,top,q,e,h,dv⟩
  by_cases same : g.p = q
  · subst q
    have le : g.e+1+1 ≤ e+1 := by
      by_contra! bad
      have hi := h.above
      rw [g.power] at hi
      exact not_le.mpr hi (Nat.pow_le_pow_right g.prime.pos (by omega))
    have more := (Nat.pow_dvd_pow g.p le).trans dv
    rw [pow_succ,← g.power] at more
    exact unit (Nat.dvd_of_mul_dvd_mul_left g.dp more)
  have cop : g.d.Coprime (q^(e+1)) := by
    rw [g.power]
    exact (((Nat.coprime_primes g.prime h.1).mpr same).pow_left _).pow_right _
  have both := cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_mul_right g.d k) dv
  exact not_le.mpr h.large ((Nat.le_of_dvd (Nat.mul_pos g.dp pos) both).trans top)

end Level

end Gap287.G23.Five
end
