import G41Average
import G41Construction
import G41Return

/-! Give the two harmonic sums and the rate unconditionally on the
constructed progression for any permissible common reservation. -/
noncomputable section
namespace Gap287.G41.Progression
open Real Finset Setup Wheel
set_option maxHeartbeats 2500000

variable {P : Finset ℕ} {v k N M : ℕ} {b : Forms}

theorem totient (pr : valid P) :
    density P = ((modulus P).totient:ℝ)/(modulus P:ℝ) := by
  have h := congrArg (fun a : ℚ => (a:ℝ)) (Nat.totient_eq_mul_prod_factors (modulus P))
  have eq : (modulus P).primeFactors = P := Nat.primeFactors_prod pr
  simp only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv,eq] at h
  have p : (0:ℝ) < modulus P := by exact_mod_cast prodPos pr
  rw [h,mul_div_cancel_left₀ _ p.ne']
  simp only [density,one_div]

theorem logBudget (pr : valid P) (hn : 1 ≤ N) (bound : ∀ p ∈ P, p ≤ N) :
    logMass P ≤ 2*log (N:ℝ) := by
  have np : 0 < (N:ℝ) := by exact_mod_cast hn
  have h := (Nat.le_of_dvd N.factorial_pos (factorialPart pr N)).trans (Nat.factorial_le_pow N)
  have q (p) (a : p ∈ P) : 0 < (p:ℝ) := by exact_mod_cast (pr p a).pos
  have t : ∏ p ∈ P, (p:ℝ)^(N/p) ≤ (N:ℝ)^N := by exact_mod_cast h
  have u := log_le_log (prod_pos (fun p a => pow_pos (q p a) _)) t
  rw [log_prod (fun p a => (pow_pos (q p a) _).ne'),log_pow] at u
  apply le_of_mul_le_mul_left _ np
  rw [mul_left_comm,logMass,mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have pp := pr p hp
  have a : 1 ≤ N/p := (Nat.le_div_iff_mul_le pp.pos).mpr (by simpa using bound p hp)
  have l := (Nat.lt_mul_div_succ N pp.pos).le.trans
    (Nat.mul_le_mul_left p (show N/p+1 ≤ 2*(N/p) by omega))
  have lr : (N:ℝ) ≤ p * (2 * ((N/p:ℕ):ℝ)) := by exact_mod_cast l
  have p0 := q p hp
  have g := mul_le_mul_of_nonneg_right lr (log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast pp.pos))
  rw [log_pow,← mul_div_assoc,div_le_iff₀ p0]
  linarith only [g]

def extended (k v : ℕ) := if v = 1 then wheel k v else insert v (wheel k v)

theorem pr (k v : ℕ) : valid (wheel k v) :=
  fun _ h => (wheelSpec.mp h).1

theorem validE (r : Reserved k v) : valid (extended k v) := by
  unfold extended
  split
  · exact pr _ _
  next h =>
    intro i hi
    obtain rfl|a := mem_insert.mp hi
    · exact (r.resolve_left h).1
    · exact pr _ _ i a

theorem below (size : k = 11*2^4079) :
    0 < Z k ∧ log (Z k:ℝ) ≤ (k:ℝ)^2/1000 := by
  have hk := (sizeFacts size).1
  have kp : 0 < k := by omega
  have low : 0 < Z k := (pow_pos kp _).trans_le (belowZ size)
  refine ⟨low,?_⟩
  have p : (0:ℝ) < k := by exact_mod_cast kp
  have sq : 1000 ≤ √(k:ℝ) := by
    rw [le_sqrt (by norm_num) p.le]
    exact_mod_cast (show (1000:ℕ)^2 ≤ k by have := (sizeFacts size).2.2.1; omega)
  have high : (Z k:ℝ) ≤ bound k := Nat.floor_le (by unfold bound;positivity)
  apply le_trans (log_le_log (Nat.cast_pos.mpr low) high)
  unfold bound
  rw [log_rpow (by norm_num),show (3/2:ℝ) = 1+1/2 by norm_num,rpow_add p,rpow_one,← sqrt_eq_rpow]
  have aux : √(k:ℝ)*log 2 ≤ (k:ℝ)/1000 := by
    nlinarith only [sq_sqrt p.le,mul_le_mul_of_nonneg_left
      (by linarith only [log_two_lt_d9,sq] : 1000*log 2 ≤ √(k:ℝ)) (sqrt_nonneg (k:ℝ))]
  linarith only [mul_le_mul_of_nonneg_left aux p.le]

theorem logCap (size : k = 11*2^4079) (r : Reserved k v) :
    logMass (extended k v) ≤ (k:ℝ)^2/100 := by
  have a := logBudget (pr k v) (below size).1 (fun _ h => (mem_Icc.mp (mem_filter.mp h).1).2)
  have b := (below size).2
  have c : (10:ℝ)^60 ≤ k := (Rate.logs size).2.2
  unfold extended
  split
  · linarith only [a,b,sq_nonneg (k:ℝ)]
  next h =>
    have np : v ∉ wheel k v := fun x => (wheelSpec.mp x).2.2 rfl
    have p : (0:ℝ) < v := by exact_mod_cast (r.resolve_left h).1.pos
    have e : log (v:ℝ)/v ≤ 1 := (div_le_one p).mpr (log_le_self p.le)
    rw [show logMass (insert v (wheel k v)) = log (v:ℝ)/v+logMass (wheel k v)
      from sum_insert np]
    nlinarith only [a,b,c,e]

theorem estimates (size : k = 11*2^4079) (r : Reserved k v) :
    cost (extended k v)+1 ≤ (k:ℝ)^4 ∧ 1 ≤ density (extended k v)*(k:ℝ)^2 := by
  have a := logCap size r
  have c : (10:ℝ)^60 ≤ k := (Rate.logs size).2.2
  clear size
  have kp : (0:ℝ) < k := by linarith
  have e := trunc (validE r) (by positivity) a
  have e' : absMass (extended k v) ≤ (k:ℝ)^2/2 := by nlinarith only [c,e]
  constructor
  · have u : 1 + logMass (extended k v) ≤ (k:ℝ)^2 := by nlinarith only [a,c]
    have l := mul_le_mul e' u (by linarith only [nonneg (validE r)]) (by positivity)
    unfold cost
    have t := one_le_pow₀ (n := 4) (by linarith only [c] : (1:ℝ) ≤ (k:ℝ)/2)
    linarith only [l,t]
  · linarith only [densityMass (validE r),mul_le_mul_of_nonneg_left e' (between (validE r)).1.le]

theorem ratio (size : k = 11*2^4079) (r : Reserved k v) :
    (1-1/(2*(k:ℝ)))*density (wheel k v) ≤ density (extended k v) ∧
    density (extended k v) ≤ density (wheel k v) := by
  have d := (between (pr k v)).1.le
  have c := (Rate.logs size).2.2
  clear size
  have kp : (0:ℝ) < k := by linarith
  unfold extended
  split
  · exact ⟨mul_le_of_le_one_left d (sub_le_self _ (by positivity)),le_rfl⟩
  next h =>
    have np : v ∉ wheel k v := fun x => (wheelSpec.mp x).2.2 rfl
    have a : 2*(k:ℝ) ≤ v := by exact_mod_cast (r.resolve_left h).2.le
    rw [show density (insert v (wheel k v)) = (1-1/(v:ℝ))*density (wheel k v)
      from prod_insert np]
    exact ⟨mul_le_mul_of_nonneg_right
      (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) a) _) d,
      mul_le_of_le_one_left d (sub_le_self _ (by positivity))⟩

theorem grow {V : ℝ} (size : k = 11*2^4079) (vp : 0 < V)
    (scale : 5000*4083*(k:ℝ)^2 < log V) : 10^60*(k:ℝ)^10 ≤ V := by
  have hk := (Rate.logs size).2.2
  clear size
  have kp : (0:ℝ) < k := by linarith
  rw [← log_le_log_iff (by positivity) vp,log_mul (by norm_num) (by positivity),log_pow,log_pow]
  push_cast
  nlinarith only [hk,log_le_self kp.le,log_le_self (by norm_num : (0:ℝ) ≤ 10),scale]

theorem lengths {V w : ℝ} (size : k = 11*2^4079) (vp : 0 < V)
    (scale : 5000*4083*(k:ℝ)^2 < log V) (wp : 0 < w) (densityBound : 1 ≤ w*(k:ℝ)^2) :
    0 < Rate.height k V ∧ Rate.height k V ≤ Rate.cut V/10^20 ∧
     (k:ℝ)^4 ≤ w*Rate.height k V / 10^20 := by
  obtain ⟨lo,hi,hk⟩ := Rate.logs size
  have a := mul_le_mul_of_nonneg_left (grow size vp scale) wp.le
  clear size
  have lp : 0 < log (k:ℝ) - 19 := by linarith
  have kp : (0:ℝ) < k := by linarith
  unfold Rate.height Rate.cut
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have q := mul_le_mul hk (show 1 ≤ log (k:ℝ)-19 by linarith) (by norm_num) kp.le
    linarith only [mul_le_mul_of_nonneg_left q vp.le,vp]
  have t := mul_le_mul_of_nonneg_right densityBound (show 0 ≤ (10:ℝ)^60*(k:ℝ)^8 by positivity)
  have r := mul_le_mul_of_nonneg_left hi.le (show 0 ≤ (k:ℝ)^5 by positivity)
  have d : (k:ℝ)^5 ≤ (k:ℝ)^8 := pow_le_pow_right₀ (by linarith) (by decide)
  rw [le_div_iff₀ (by norm_num),← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [a,t,r,d,show 0 ≤ (k:ℝ)^5 by positivity]

def data (M : ℕ) (s : Genuine b v) : Main.Data where
  b := b
  M := M
  R := Wheel.modulus (extended b.k v)
  w := density (wheel b.k v)
  w' := density (extended b.k v)
  balanced := s.equal

variable (s : Genuine b v) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

theorem scale : 5000*4083*(b.k:ℝ)^2 < log (Length.V b M) := by
  have m : 0 < log (M:ℝ) := by linarith only [b.logLarge big]
  have a := log_lt_log (by positivity) (Length.half b big)
  rw [log_div m.ne' (by norm_num)] at a
  have l : (2:ℝ) ≤ b.k := by exact_mod_cast b.kLower
  nlinarith only [a,b.scaleStrong big,l,log_two_lt_d9]

theorem harmonics : Main.H (data M s) := by
  have vpos := Length.logPower b big
  have P := validE s.reserved
  have dp := (between P).1
  obtain ⟨cost,db⟩ := estimates b.size s.reserved
  obtain ⟨hp,sm,er⟩ := lengths b.size vpos (scale big) dp db
  obtain ⟨lo,hi⟩ := ratio b.size s.reserved
  have cp : 0 ≤ Rate.cut (Length.V b M) := by unfold Rate.cut;positivity
  refine ⟨vpos,(between (pr b.k v)).1,dp,lo,hi,sm,er,?_,?_⟩
  · have a := (Average.summation P (Average.second hp) cp).trans cost
    rw [← mul_assoc] at a
    exact a
  · have a := (Average.summation P (Average.first hp) cp).trans cost
    rw [← mul_assoc] at a
    exact a

theorem rate :
    35 < (b.k:ℝ) * (data M s).d ∧ (b.k:ℝ) * (data M s).d < 36 :=
  Rate.fromHarmonics b.size (harmonics s big)

variable {q : Test.Prices}
theorem gap (single : Main.Single (data M s)) (pair : Main.Pair (data M s) q) :
    (∃ z, 29970*M < 80001*z ∧ z+1 ≤ M ∧ G33.Omitted M z) ∧ G33.Safe M :=
  Main.gap big (harmonics s big) single pair

omit big in
theorem actual (N : ℕ) : (data N s).R = Nat.lcm b.W v ∧
    (data N s).w = (b.W.totient:ℝ)/b.W ∧
    (data N s).w' = (((data N s).R).totient:ℝ)/(data N s).R := by
  refine ⟨?_,?_,totient (validE s.reserved)⟩
  · change Wheel.modulus (extended b.k v) = _
    rw [s.wheel]
    unfold extended
    split
    next h => simp [W,h,Wheel.modulus]
    next h =>
      have pp := (s.reserved.resolve_left h).1
      have np : v ∉ wheel b.k v := fun x => (wheelSpec.mp x).2.2 rfl
      have cop : v.Coprime (W b.k v) := pp.coprime_iff_not_dvd.mpr fun d =>
        np ((onWheel pp).mp d)
      rw [Nat.lcm_comm,cop.lcm_eq_mul]
      exact prod_insert np
  · rw [s.wheel]; exact totient (pr b.k v)

omit big in
theorem assigned {a : ℕ} (ha : 8191 ≤ a)
    (single : Main.Single (data (Family.maximum a) s))
    (pair : Main.Pair (data (Family.maximum a) s) q) :
    G33.Safe (Family.maximum a) :=
  (gap s ((Family.current a).mpr ha) single pair).2

#print axioms totient
#print axioms logBudget
#print axioms pr
#print axioms validE
#print axioms below
#print axioms logCap
#print axioms estimates
#print axioms ratio
#print axioms grow
#print axioms lengths
#print axioms scale
#print axioms harmonics
#print axioms rate
#print axioms gap
#print axioms actual
#print axioms assigned
end Gap287.G41.Progression
