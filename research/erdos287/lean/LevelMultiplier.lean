import LevelDefs

/-! For each prime the enlarged multiplier has exactly the active
exponents with length at least the threshold, in addition to those in D. -/

noncomputable section
namespace Gap287.G23.LevelClear
open Finset Five Real
open scoped Classical

variable {N D p e k n : ℕ} {u : ℝ}

/-- A concrete choice satisfying the two structural hypotheses. -/
def basic (N : ℕ) : ℕ :=
  Nat.lcm (small N) (∏ p ∈ N.primesLE, p^(Nat.log p N-17))

theorem basic_basis (s : Scale (log N) u) : Basis N (basic N) u := by
  have dp : 0 < basic N := by
    refine Nat.lcm_pos (Nat.lcmUpto_pos _) (prod_pos fun p hp => ?_)
    exact pow_pos (Nat.mem_primesLE.mp hp).2.pos _
  refine ⟨s,dp,Nat.dvd_lcm_left _ _,fun p hp => ?_⟩
  by_cases low : p ≤ N
  · have dv : p^(Nat.log p N-17) ∣ basic N :=
      (dvd_prod_of_mem (fun q => q^(Nat.log q N-17)) (Nat.mem_primesLE.mpr ⟨low,hp⟩)).trans
        (Nat.dvd_lcm_right _ _)
    have := (hp.pow_dvd_iff_le_factorization dp.ne').mp dv
    omega
  · rw [Nat.log_of_lt (lt_of_not_ge low)]
    omega

theorem divides_upto (pos : 0 < n) (le : n ≤ k) : n ∣ Nat.lcmUpto k :=
  Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨pos,le⟩)

theorem active_iff (dp : 0 < D) (hp : p.Prime) :
    active N D p (e+1) ↔ D.factorization p < e+1 ∧ e+1 ≤ Nat.log p N := by
  rw [active,hp.pow_dvd_iff_le_factorization dp.ne',not_le,and_comm]
  have h : e+1 ≤ Nat.log p N ↔ p^(e+1) ≤ N := by
    by_cases nz : N = 0
    · subst N
      simp [Nat.log_zero_right,not_le.mpr (pow_pos hp.pos (e+1))]
    · exact Nat.le_log_iff_pow_le hp.one_lt nz
  rw [h]

theorem base_dvd (N D : ℕ) (u : ℝ) : D ∣ enlarged N D u := Nat.dvd_lcm_left _ _

theorem Basis.enlarged_pos (b : Basis N D u) : 0 < enlarged N D u :=
  Nat.lcm_pos b.pos (Nat.lcmUpto_pos _)

theorem Basis.exponent (b : Basis N D u) (hp : p.Prime) :
    (enlarged N D u).factorization p = max (D.factorization p) (Nat.log p (cap N u)) := by
  rw [enlarged,Nat.factorization_lcm b.pos.ne' (Nat.lcmUpto_ne_zero _),
      Finsupp.sup_apply,Nat.factorization_lcmUpto _ hp]

theorem Basis.cp (b : Basis N D u) : 0 < cutoff (log N) u :=
  lt_of_lt_of_le (by norm_num) b.scale.threshold

theorem Basis.adjoin (b : Basis N D u) (hp : p.Prime) :
    p^(e+1) ∣ enlarged N D u ↔
      p^(e+1) ∣ D ∨ cutoff (log N) u ≤ length N p e := by
  have pos : (0:ℝ) < ((p^(e+1):ℕ):ℝ) := Nat.cast_pos.mpr (pow_pos hp.pos _)
  rw [hp.pow_dvd_iff_le_factorization b.enlarged_pos.ne',b.exponent hp,le_max_iff,
      hp.pow_dvd_iff_le_factorization b.pos.ne',length,le_div_iff₀ pos,mul_comm]
  refine or_congr Iff.rfl ?_
  rw [← le_div_iff₀ b.cp]
  constructor
  · intro le
    have nz : cap N u ≠ 0 := by
      intro eq
      rw [eq,Nat.log_zero_right] at le
      omega
    exact (Nat.cast_le.mpr (Nat.pow_le_of_le_log nz le)).trans
      (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) b.cp.le))
  · intro le
    exact Nat.le_log_of_pow_le hp.one_lt (Nat.le_floor le)

theorem Basis.outside (b : Basis N D u) (site : n ∈ interval N u) (off : ¬ short N D u n) :
    n ∣ enlarged N D u := by
  obtain ⟨low,high⟩ := mem_Icc.mp site
  refine (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr ?_
  intro p j hp dvd
  cases j with
  | zero => simp
  | succ e =>
    rw [b.adjoin hp]
    refine or_iff_not_imp_left.mpr fun miss => ?_
    have act : active N D p (e+1) :=
      ⟨(Nat.le_of_dvd (b.lo_pos.trans_le low) dvd).trans high,miss⟩
    apply (le_div_iff₀ (Nat.cast_pos.mpr (pow_pos hp.pos (e+1)) : (0:ℝ) < _)).mpr
    exact not_lt.mp fun bad => off ⟨low,high,p,e,⟨hp,act,bad⟩,dvd⟩

theorem Basis.contains_small (b : Basis N D u) (pos : 0 < n)
    (le : (n:ℝ) ≤ (N:ℝ)^(0.667:ℝ)) : n ∣ D :=
  (divides_upto pos (Nat.le_floor le)).trans b.contains

end Gap287.G23.LevelClear
end
