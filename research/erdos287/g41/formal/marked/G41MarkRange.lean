import G41MarkIntervals

/-! The complete modulus has a moving squarefree part with exponent .499
and the actual fixed part from the tested label. Both avoid the reservation. -/
noncomputable section
namespace Gap287.G41.Marked
open Finset Real Setup Length Rounding Gap287.G41.Polynomial
set_option maxHeartbeats 1900000

variable {b : Forms} {M v i p k R : ℕ} {u : ℝ} {l r : Option ℕ}

def modulus (b : Forms) (i : ℕ) (m n : Fin b.k → ℕ) :=
  complete (support m ∪ support n) (F b i)

theorem movingDivides {m n : Fin k → ℕ}
    (hm : Squarefree (∏ j, m j)) (hn : Squarefree (∏ j, n j)) :
    (∏ p ∈ support m ∪ support n, p) ∣ (∏ j, m j) * ∏ j, n j := by
  have d := Nat.prod_primeFactors_dvd ((∏ j, m j)*(∏ j, n j))
  rw [Nat.primeFactors_mul hm.ne_zero hn.ne_zero] at d
  exact d

theorem movingBound {m n : Fin k → ℕ} (vp : 0 < u)
    (hm : m ∈ rows k u R none) (hn : n ∈ rows k u R r) :
    (↑(∏ p ∈ support m ∪ support n, p : ℕ):ℝ) ≤ exp (0.499*u) := by
  have d := movingDivides (rowSquarefree hm) (rowSquarefree hn)
  have h := Nat.le_of_dvd
    (Nat.mul_pos (Nat.pos_of_ne_zero (rowSquarefree hm).ne_zero)
      (Nat.pos_of_ne_zero (rowSquarefree hn).ne_zero)) d
  apply (Nat.cast_le.mpr h).trans
  rw [Nat.cast_mul]
  have a : (↑(∏ j, m j : ℕ):ℝ) ≤ exp (0.0125*u) := by simpa using rowCut hm
  apply (mul_le_mul a (rowProduct vp hn) (by positivity) (exp_pos _).le).trans
  rw [← exp_add,show 0.0125*u+0.4865*u=0.499*u by ring]

theorem slope (hi : i ∈ range b.k) : A b i ∣ b.D :=
  ⟨b.c i, (Nat.div_mul_cancel (multiplier b hi)).symm⟩

theorem avoids (s : Genuine b v) (hi : i ∈ range b.k) (prime : v.Prime)
    {m n : Fin b.k → ℕ} (hm : m ∈ rows b.k u (b.W.lcm v) l)
    (hn : n ∈ rows b.k u (b.W.lcm v) r) : ¬ v ∣ modulus b i m n := by
  have free : ¬ v ∣ b.W := fun d => ((s.primes prime).1.mp d).2 rfl
  have vd : ¬ v ∣ b.D := fun d => free (s.fixed prime d).1
  intro h
  rcases prime.dvd_mul.mp h with mov|fixed
  · have miss (t : Fin b.k → ℕ) (p : (∏ j, t j).Coprime (b.W.lcm v))
        (h : v ∣ ∏ j, t j) : False := by
      apply prime.not_dvd_one
      rw [← p.gcd_eq_one]
      exact Nat.dvd_gcd h (Nat.dvd_lcm_right ..)
    exact (prime.dvd_mul.mp (mov.trans (movingDivides (rowSquarefree hm)
      (rowSquarefree hn)))).elim (miss m (rowCoprime hm)) (miss n (rowCoprime hn))
  exact (prime.dvd_mul.mp fixed).elim (fun d => vd (d.trans (slope hi))) free

theorem fixedFree (hi : i ∈ range b.k) (pr : p.Prime) (cop : p.Coprime b.W)
    (nd : ¬ p ∣ b.D) : p.Coprime (F b i) :=
  Nat.coprime_mul_iff_right.mpr
    ⟨pr.coprime_iff_not_dvd.mpr (fun d => nd (d.trans (slope hi))),cop⟩

variable (s : Genuine b v) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
variable (hi : i ∈ range b.k)

include big in
theorem shrink (b : Forms) : V b M ^ (0.005:ℝ) < 0.0005*V b M := by
  have vp := logPower b big
  have kp : (2:ℝ) ≤ b.k := by exact_mod_cast b.kLower
  rw [← log_lt_log_iff (rpow_pos_of_pos vp _) (by positivity),
    log_rpow vp,log_mul (by norm_num) vp.ne',
    show (0.0005:ℝ) = (2000:ℝ)⁻¹ by norm_num,log_inv]
  nlinarith only [workingLog b big,kp,log_le_self (by norm_num : (0:ℝ) ≤ 2000)]

include s big hi

theorem admissible {m n : Fin b.k → ℕ}
    (hm : m ∈ rows b.k (V b M) (b.W.lcm v) none)
    (hn : n ∈ rows b.k (V b M) (b.W.lcm v) r)
    {c : ℝ} (lo : 1 ≤ c) (top : c ≤ 3) :
    modulus b i m n ∈ moduli v (x b M i c) := by
  have vp := logPower b big
  have fp : 0 < F b i := Nat.mul_pos (slopeRange b hi).1 ((Nat.zero_le _).trans_lt s.interval.2)
  have fg : (F b i:ℝ) ≤ exp (0.0005*V b M) := by
    rw [← log_le_iff_le_exp (Nat.cast_pos.mpr fp)]
    exact ((s.fixedBudget hi).trans ((absorbsF b big).trans (shrink big b))).le
  have xp := endpoint b (show 0 < M by have := Forms.large big;omega)
  have le : V b M ≤ log (x b M i c) := log_le_log xp (endpointBounds b big hi lo top).1
  rw [memModuli]
  refine ⟨⟨Nat.mul_pos (prod_pos (fun p hp => (bothFree s hm hn hp).1.pos)) fp,?_⟩,?_⟩
  · rw [modulus,complete,Nat.cast_mul]
    apply (mul_le_mul (movingBound vp hm hn) fg (by positivity) (exp_pos _).le).trans
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [le])
  exact s.reserved.imp_right (fun h => avoids s hi h.1 hm hn)

theorem primeLarger {m n : Fin b.k → ℕ}
    (hm : m ∈ rows b.k (V b M) (b.W.lcm v) none)
    (hn : n ∈ rows b.k (V b M) (b.W.lcm v) r)
    (hp : p ∈ support m ∪ support n) {u : ℕ} (hu : u ∈ b.sample M) :
    p < b.T i u := by
  have d := dvd_prod_of_mem (fun p => p) hp
  have pos := prod_pos (s := support m ∪ support n) (fun p hp => (bothFree s hm hn hp).1.pos)
  have step : (p:ℝ) ≤ exp (0.499*V b M) :=
    (Nat.cast_le.mpr (Nat.le_of_dvd pos d)).trans (movingBound (logPower b big) hm hn)
  have test := (forms b big hi hu).1
  have hit : 0 < (b.T i u:ℝ) := by
    by_contra! bad
    have z := le_antisymm bad (Nat.cast_nonneg _)
    rw [z,log_zero] at test
    exact (logPower b big).not_ge test
  have small : 0.499*V b M < log (b.T i u:ℝ) := by linarith only [test,logPower b big]
  exact Nat.cast_lt (α := ℝ) |>.mp (step.trans_lt ((lt_log_iff_exp_lt hit).mp small))

#print axioms movingDivides
#print axioms movingBound
#print axioms slope
#print axioms avoids
#print axioms fixedFree
#print axioms shrink
#print axioms admissible
#print axioms primeLarger
end Gap287.G41.Marked
