import G41Cutoff

/-! The extended wheel, its exact density and the prime logarithm budget.
The budget uses only the elementary factorial estimate of G41PrimeBudget. -/
noncomputable section
namespace Gap287.G41.Setup
open Real Finset
set_option maxHeartbeats 1800000

variable {k v p : ℕ} {P : Finset ℕ}

def enlarged (k v : ℕ) := if v = 1 then wheel k v else insert v (wheel k v)

theorem primeSet (r : Reserved k v) :
    p ∈ enlarged k v ↔ p.Prime ∧ ((p:ℝ) ≤ bound k ∨ p = v) := by
  rcases r with eq|⟨pr,_⟩
  · rw [enlarged,if_pos eq,wheelSpec,eq]
    exact ⟨fun h => ⟨h.1,Or.inl h.2.1⟩,fun h =>
      ⟨h.1,h.2.resolve_right h.1.ne_one,h.1.ne_one⟩⟩
  rw [enlarged,if_neg pr.ne_one,mem_insert,wheelSpec]
  constructor
  · rintro (e|h)
    · exact ⟨e.symm ▸ pr,Or.inr e⟩
    exact ⟨h.1,Or.inl h.2.1⟩
  intro h
  by_cases e : p = v
  · exact Or.inl e
  exact Or.inr ⟨h.1,h.2.resolve_right e,e⟩

theorem extendedModulus (r : Reserved k v) :
    (∏ p ∈ enlarged k v, p) = Nat.lcm (W k v) v := by
  rcases r with eq|⟨pr,_⟩
  · simp [enlarged,eq,W]
  have fresh : v ∉ wheel k v := fun h => (wheelSpec.mp h).2.2 rfl
  have cp := pr.coprime_iff_not_dvd.mpr (mt (onWheel pr).mp fresh)
  rw [enlarged,if_neg pr.ne_one,prod_insert fresh,Nat.lcm_comm,cp.lcm_eq_mul]
  rfl

theorem densityEq (pr : ∀ p ∈ P, Nat.Prime p) :
    ((∏ p ∈ P, p).totient:ℝ) / (∏ p ∈ P, p : ℕ) = ∏ p ∈ P, (1-1/(p:ℝ)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P fresh ih =>
    have pp := pr p (mem_insert_self ..)
    have rest : ∀ q ∈ P, Nat.Prime q := fun _ h => pr _ (mem_insert_of_mem h)
    have cp : Nat.Coprime p (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr fun q h =>
      (Nat.coprime_primes pp (rest q h)).mpr (fun e => fresh (e.symm ▸ h))
    have pos : 0 < (p:ℝ) := by exact_mod_cast pp.pos
    rw [prod_insert fresh,prod_insert fresh,Nat.totient_mul cp,
      Nat.totient_prime pp,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub pp.pos,
      ← div_mul_div_comm,ih rest,Nat.cast_one]
    rw [sub_div,div_self pos.ne']

theorem wheelRatios (hk : 0 < k) (r : Reserved k v) :
    (1-1/(2*(k:ℝ))) * (∏ p ∈ wheel k v, (1-1/(p:ℝ))) ≤
      ∏ p ∈ enlarged k v, (1-1/(p:ℝ)) ∧
    (∏ p ∈ enlarged k v, (1-1/(p:ℝ))) ≤ ∏ p ∈ wheel k v, (1-1/(p:ℝ)) := by
  have base : 0 ≤ ∏ p ∈ wheel k v, (1-1/(p:ℝ)) := by
    rw [← densityEq (fun _ h => (wheelSpec.mp h).1)]
    positivity
  rcases r with e|⟨pp,high⟩
  · rw [enlarged,if_pos e]
    exact ⟨mul_le_of_le_one_left base (sub_le_self _ (by positivity)),le_rfl⟩
  have fresh : v ∉ wheel k v := fun h => (wheelSpec.mp h).2.2 rfl
  rw [enlarged,if_neg pp.ne_one,prod_insert fresh]
  exact ⟨mul_le_mul_of_nonneg_right (sub_le_sub_left (one_div_le_one_div_of_le
    (by positivity) (by exact_mod_cast high.le)) _) base,
    mul_le_of_le_one_left base (sub_le_self _ (by positivity))⟩

theorem logSieve {n : ℕ} (np : 0 < n)
    (pr : ∀ p ∈ P, Nat.Prime p) (cap : ∀ p ∈ P, p ≤ n) :
    ∑ p ∈ P, log (p:ℝ)/p ≤ 2*log (n:ℝ) := by
  have pos : (0:ℝ) < n := by exact_mod_cast np
  have realP (p : ℕ) (hp : p ∈ P) : (0:ℝ) < p := by exact_mod_cast (pr p hp).pos
  have step : ∑ p ∈ P, ((n/p:ℕ):ℝ)*log (p:ℝ) ≤ n*log (n:ℝ) := by
    have b := (Nat.le_of_dvd n.factorial_pos (factorialPart pr n)).trans (Nat.factorial_le_pow n)
    have ll : (∏ p ∈ P, (p:ℝ)^(n/p:ℕ)) ≤ (n:ℝ)^n := by exact_mod_cast b
    have h := log_le_log (prod_pos fun _ hp => pow_pos (realP _ hp) _) ll
    rw [log_prod (fun _ hp => (pow_pos (realP _ hp) _).ne'),log_pow] at h
    simpa only [log_pow] using h
  apply le_of_mul_le_mul_left _ pos
  rw [mul_sum]
  apply le_trans _ (show 2 * ∑ p ∈ P, ((n/p:ℕ):ℝ)*log (p:ℝ) ≤ n*(2*log (n:ℝ))
    by linarith only [step])
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have pp := (pr p hp).pos
  have qp : 1 ≤ n/p := (Nat.le_div_iff_mul_le pp).mpr (by simpa using cap p hp)
  have bd := (Nat.lt_mul_div_succ n pp).le.trans
    (Nat.mul_le_mul_left p (show n/p+1 ≤ 2*(n/p) by omega))
  have cmp : (n:ℝ) / p ≤ 2*((n/p:ℕ):ℝ) := by
    rw [div_le_iff₀ (realP p hp),mul_comm]
    exact_mod_cast bd
  have lp : 0 ≤ log (p:ℝ) := log_nonneg (by exact_mod_cast pp)
  rw [← mul_div_assoc, mul_div_right_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right cmp lp

theorem logWheel (size : k = 11 * 2^4079) (v : ℕ) :
    ∑ p ∈ wheel k v, log (p:ℝ)/p ≤ 2*(k:ℝ)^(3/2:ℝ)*log 2 := by
  have kp : 0 < k := by have := (sizeFacts size).1;omega
  have zp := (pow_pos kp _).trans_le (belowZ size)
  have up : (Z k:ℝ) ≤ bound k := Nat.floor_le (by unfold bound;positivity)
  apply (logSieve (P := wheel k v) zp (fun _ hp => (wheelSpec.mp hp).1)
    (fun _ hp => (mem_Icc.mp (mem_filter.mp hp).1).2)).trans
  have cmp := log_le_log (Nat.cast_pos.mpr zp) up
  rw [bound,log_rpow (by norm_num)] at cmp
  linarith only [cmp]

theorem logExtended (size : k = 11 * 2^4079) (r : Reserved k v) :
    ∑ p ∈ enlarged k v, log (p:ℝ)/p ≤ 2*(k:ℝ)^(3/2:ℝ)*log 2+1 := by
  have main := logWheel size v
  rcases r with e|⟨pp,_⟩
  · rw [enlarged,if_pos e]
    exact main.trans (le_add_of_nonneg_right zero_le_one)
  have fresh : v ∉ wheel k v := fun h => (wheelSpec.mp h).2.2 rfl
  rw [enlarged,if_neg pp.ne_one,sum_insert fresh,add_comm]
  exact add_le_add main ((div_le_one (Nat.cast_pos.mpr pp.pos)).mpr (log_le_self (Nat.cast_nonneg v)))

#print axioms primeSet
#print axioms extendedModulus
#print axioms densityEq
#print axioms wheelRatios
#print axioms logSieve
#print axioms logWheel
#print axioms logExtended
end Gap287.G41.Setup
