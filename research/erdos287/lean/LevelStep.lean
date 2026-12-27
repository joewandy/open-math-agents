import LevelMultiplier

/-! A descent by a factor p always exposes a genuine level.
Every admissible index divides its prime-free cofactor. -/

noncomputable section
namespace Gap287.G23.LevelClear
open Finset Five Real
open scoped Classical

variable {N D M p e k c : ℕ} {u : ℝ}

theorem Basis.high (b : Basis N D u) (hp : p.Prime) (miss : ¬p^(e+1) ∣ D) :
    (N:ℝ)^(0.667:ℝ) < ((p^(e+1):ℕ):ℝ) :=
  lt_of_not_ge fun le => miss (b.contains_small (pow_pos hp.pos _) le)

theorem Basis.short_length (b : Basis N D u) (hp : p.Prime) (miss : ¬p^(e+1) ∣ D) :
    length N p e < (N:ℝ)^(0.333:ℝ) := by
  have np : (0:ℝ) < N := by linarith [b.N_big]
  apply (div_lt_iff₀ (Nat.cast_pos.mpr (pow_pos hp.pos (e+1)) : (0:ℝ) < _)).mpr
  calc
    (N:ℝ) = (N:ℝ)^(0.333:ℝ) * (N:ℝ)^(0.667:ℝ) := by
      rw [← rpow_add np,show (0.333:ℝ)+0.667=1 by norm_num,rpow_one]
    _ < _ := mul_lt_mul_of_pos_left (b.high hp miss) (rpow_pos_of_pos np _)

theorem Basis.digit_length (b : Basis N D u) (hp : p.Prime) (miss : ¬p^(e+1) ∣ D) :
    length N p e < (p:ℝ)^17 := by
  apply (div_lt_iff₀ (Nat.cast_pos.mpr (pow_pos hp.pos (e+1)) : (0:ℝ) < _)).mpr
  have high : N < p^(17+(e+1)) := by
    by_contra! le
    have := Nat.le_log_of_pow_le hp.one_lt le
    exact miss ((hp.pow_dvd_iff_le_factorization b.pos.ne').mpr
      (by have := b.gap p hp; omega))
  rw [pow_add] at high
  exact_mod_cast high

theorem Basis.actual (b : Basis N D u) (hp : p.Prime) (miss : ¬p^(e+1) ∣ D)
    (dvd : p^(e+1) ∣ enlarged N D u) : Actual N p e u :=
  ⟨b.scale,hp,((b.adjoin hp).mp dvd).resolve_left miss,
   b.short_length hp miss,b.digit_length hp miss⟩

theorem active_level (h : Actual N p e u) (miss : ¬p^(e+1) ∣ D) :
    active N D p (e+1) := by
  have one : 1 ≤ length N p e := (by norm_num : (1:ℝ) ≤ 2).trans
    (h.scale.threshold.trans h.active)
  have hi := (le_div_iff₀ (Nat.cast_pos.mpr (pow_pos h.prime.pos (e+1)) :
    (0:ℝ) < _)).mp one
  rw [one_mul] at hi
  exact ⟨Nat.cast_le.mp hi,miss⟩

theorem Basis.cofactor (b : Basis N D u) (h : Actual N p e u) (low : 0 < k)
    (unit : ¬p ∣ k) (top : p^(e+1)*k < N) (dv : D ∣ p^(e+1)*c) : k ∣ c := by
  have lt : (k:ℝ) < length N p e := by
    rw [length,lt_div_iff₀ (Nat.cast_pos.mpr (pow_pos h.prime.pos _)),mul_comm]
    exact_mod_cast top
  have le : (k:ℝ) ≤ (N:ℝ)^(0.667:ℝ) := (lt.trans h.small).le.trans
    (rpow_le_rpow_of_exponent_le (by linarith [b.N_big]) (by norm_num))
  exact (h.prime.coprime_pow_of_not_dvd unit).dvd_of_dvd_mul_left
    ((b.contains_small low le).trans dv)

theorem removed_power (hp : p.Prime) (unit : ¬ p ∣ c) : ¬ p^(e+1) ∣ p^e*c := by
  rw [pow_succ]
  exact fun dv => unit (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) dv)

/-- Choose a prime dividing M/D. Removing its top digit keeps D
as a divisor and strictly reduces M. This also works for repeated digits. -/
theorem Basis.step (b : Basis N D u) (dvd : D ∣ M) (top : M ∣ enlarged N D u)
    (diff : M ≠ D) :
    ∃ p e c : ℕ, M = p^(e+1)*c ∧ Actual N p e u ∧ active N D p (e+1) ∧ ¬p ∣ c ∧
      D ∣ p^e*c ∧ p^e*c < M := by
  have pos := Nat.pos_of_dvd_of_pos top b.enlarged_pos
  obtain ⟨t,ht⟩ := dvd
  have non : t ≠ 1 := fun eq => diff (by rw [ht,eq,mul_one])
  obtain ⟨p,hp,w,hw⟩ := Nat.exists_prime_and_dvd non
  have old : M = p*(D*w) := by rw [ht,hw,mul_left_comm]
  have rp : 0 < D*w := Nat.pos_of_mul_pos_left (old ▸ pos : 0 < p*(D*w))
  obtain ⟨e,c,unit,hc⟩ := Nat.exists_eq_pow_mul_and_not_dvd rp.ne' p hp.ne_one
  have eq : M = p^(e+1)*c := by rw [old,hc,pow_succ',mul_assoc]
  have dv : D ∣ p^e*c := hc ▸ (Nat.dvd_mul_right D w)
  have miss : ¬p^(e+1) ∣ D := fun bad => removed_power hp unit (bad.trans dv)
  have high : p^(e+1) ∣ enlarged N D u := by
    apply dvd_trans _ top
    rw [eq]
    exact Nat.dvd_mul_right _ _
  have h := b.actual hp miss high
  refine ⟨p,e,c,eq,h,active_level h miss,unit,dv,?_⟩
  rw [← hc,old]
  exact lt_mul_of_one_lt_left rp hp.one_lt

end Gap287.G23.LevelClear
end
