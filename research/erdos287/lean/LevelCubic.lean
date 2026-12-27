import LevelMultiplier

/-! The cubic and quartic multiplier in g23/cubics/README.md. The simpler sufficient cubic threshold p^15 gives the digit bound. -/

noncomputable section
namespace Gap287.G23.LevelClear
open Finset Five Real
open scoped Classical

namespace Cubic

def table (p : ℕ) : ℕ :=
  if p = 2 then 15 else if p = 3 then 11 else if p = 5 then 8 else
  if p = 7 then 7 else if p = 11 ∨ p = 13 then 6 else 5

def threshold (p d q : ℕ) : ℝ :=
  (2:ℝ)^q * (max 1 (log p / (q * log 2)))^(d+1)

def three (p : ℕ) : ℝ :=
  if p ≤ 23 then (p:ℝ)^(table p) else min (threshold p 3 234) ((26*(p:ℝ))^3)

def four (p : ℕ) : ℝ := min (threshold p 4 400) (4*(67*(p:ℝ))^4)

def eligible (N p f : ℕ) :=
  (3 ∣ f ∧ three p ≤ N / ((p^f:ℕ):ℝ)) ∨
  (4 ∣ f ∧ 17 ≤ p ∧ four p ≤ N / ((p^f:ℕ):ℝ))

def E (N p : ℕ) : ℕ :=
  max (Nat.log p ⌊(N:ℝ)^(0.667:ℝ)⌋₊)
    (((Icc 1 (Nat.log p N)).filter (eligible N p)).sup id)

def D (N : ℕ) := ∏ p ∈ N.primesLE, p^E N p

variable {N p j : ℕ} {u : ℝ}

theorem threshold_le (hp : p.Prime) : three p ≤ (p:ℝ)^15 := by
  have one : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  unfold three
  split
  · apply pow_le_pow_right₀ one
    unfold table
    split_ifs <;> norm_num
  · apply (min_le_right _ _).trans
    have cmp : (26:ℝ) ≤ (p:ℝ)^4 := by
      have high : (24:ℝ) ≤ p := by exact_mod_cast (show 24 ≤ p by omega)
      exact (by norm_num : (26:ℝ) ≤ 24^4).trans (pow_le_pow_left₀ (by norm_num) high _)
    calc
      _ ≤ ((p:ℝ)^4*p)^3 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right cmp (Nat.cast_nonneg _)) _
      _ = (p:ℝ)^15 := by rw [← pow_succ,← pow_mul]

theorem positive (N : ℕ) : 0 < D N :=
  prod_pos fun _ hp => pow_pos (Nat.mem_primesLE.mp hp).2.pos _

theorem power (hp : p.Prime) (le : p ≤ N) (bound : j ≤ E N p) : p^j ∣ D N :=
  (Nat.pow_dvd_pow p bound).trans (dvd_prod_of_mem
    (fun q => q^E N q) (Nat.mem_primesLE.mpr ⟨le,hp⟩))

theorem includes (s : Scale (log N) u) : small N ∣ D N := by
  have one : (1:ℝ) ≤ N := le_trans (by norm_num) (basic_basis s).N_big
  have cmp : (N:ℝ)^(0.667:ℝ) ≤ N := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le one
      (by norm_num : (0.667:ℝ) ≤ 1)
  have lt : ⌊(N:ℝ)^(0.667:ℝ)⌋₊ ≤ N :=
    Nat.cast_le.mp ((Nat.floor_le (by positivity)).trans cmp)
  refine (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr ?_
  intro p j hp dv
  rw [small,hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _),
    Nat.factorization_lcmUpto _ hp] at dv
  by_cases mem : p ≤ N
  · exact power hp mem (dv.trans (le_max_left _ _))
  · rw [Nat.log_of_lt (lt_of_le_of_lt lt (lt_of_not_ge mem))] at dv
    simp [show j = 0 by omega]

theorem cubic (hp : p.Prime) (pos : 0 < j) (mult : 3 ∣ j)
    (high : p^(j+15) ≤ N) : p^j ∣ D N := by
  have le := Nat.le_log_of_pow_le hp.one_lt high
  have cap : p^j ≤ N := (Nat.pow_le_pow_right hp.pos (by omega : j ≤ j+15)).trans high
  have low : p ≤ N := (Nat.le_of_dvd (pow_pos hp.pos j) (dvd_pow_self p pos.ne')).trans cap
  have entry : eligible N p j := by
    refine Or.inl ⟨mult,(threshold_le hp).trans ?_⟩
    rw [le_div_iff₀ (Nat.cast_pos.mpr (pow_pos hp.pos _)),mul_comm]
    rw [pow_add] at high
    exact_mod_cast high
  exact power hp low ((Finset.le_sup (f := id)
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,by omega⟩,entry⟩)).trans (le_max_right _ _))

theorem basis (s : Scale (log N) u) : Basis N (D N) u := by
  refine ⟨s,positive _,includes s,fun p hp => ?_⟩
  let j := 3*((Nat.log p N-15)/3)
  by_cases pos : 0 < j
  · have nz : N ≠ 0 := by
      intro eq
      have high := (basic_basis s).N_big
      rw [eq,Nat.cast_zero] at high
      norm_num at high
    have high : p^(j+15) ≤ N := Nat.pow_le_of_le_log nz (by unfold j at *; omega)
    have cap := (hp.pow_dvd_iff_le_factorization (positive N).ne').mp
      (cubic hp pos (Nat.dvd_mul_right _ _) high)
    unfold j at *
    omega
  · unfold j at *
    omega

end Cubic

end Gap287.G23.LevelClear
end
