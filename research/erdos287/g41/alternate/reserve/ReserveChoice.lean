import ReserveEndpoints
import ReserveQuadratic

/-! Choose a large prime factor of the possible exceptional conductor
before constructing the shifts. Filter before taking the weighted mean. -/
noncomputable section
namespace Gap287.G41.Reservation
open Finset Real Setup Length Marked
open scoped Classical
set_option maxHeartbeats 2000000

variable {m r v : ℕ} {b : Forms}

/-- The numerical properties supplied by the exceptional-zero theorem,
or conductor 1 when there is no exceptional character. -/
def Candidate (m r : ℕ) : Prop := r = 1 ∨
  (1 < r ∧ r ≤ 8 * ∏ p ∈ r.primeFactors, p) ∧
  (r:ℝ) ≤ exp ((log m)^(0.4:ℝ)) ∧
  100 / (√(r:ℝ) * (log r)^2) ≤ 1 / (20*(log m)^(0.4:ℝ))

/-- Input from the single possible exceptional zero before any shifts.
The factors of the conductor are handled by elementary descent. -/
def Conductor (m r : ℕ) : Prop := r = 1 ∨
  1 < r ∧ (∃ χ : DirichletCharacter ℂ r, χ.IsPrimitive ∧ χ^2 = 1) ∧
  (r:ℝ) ≤ exp ((log m)^(0.4:ℝ)) ∧
  100 / (√(r:ℝ) * (log r)^2) ≤ 1 / (20*(log m)^(0.4:ℝ))

theorem candidate (h : Conductor m r) : Candidate m r := by
  rcases h with e|⟨p,⟨χ,hp,hq⟩,upper,bound⟩
  · exact Or.inl e
  · let : NeZero r := ⟨(zero_lt_one.trans p).ne'⟩
    exact Or.inr ⟨⟨p,conductorRadical hp hq⟩,upper,bound⟩

private theorem radical (k r : ℕ) (kp : 0 < k)
    (limited : ∀ p ∈ r.primeFactors, p ≤ k^2)
    (structureBound : r ≤ 8 * ∏ p ∈ r.primeFactors, p) :
    r ≤ 8 * (k^2)^(k^2) := by
  have sub : r.primeFactors ⊆ Icc 1 (k^2) :=
    fun p hp => mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,limited p hp⟩
  have c : r.primeFactors.card ≤ k^2 :=
    (card_le_card sub).trans (by rw [Nat.card_Icc]; omega)
  exact structureBound.trans (Nat.mul_le_mul_left 8
    ((prod_le_pow_card r.primeFactors (fun p => p) (k^2) limited).trans
      (Nat.pow_le_pow_right (by positivity) c)))

theorem largeFactor (b : Forms) (big : Family.threshold (Family.exponent 4083 4079) ≤ m)
    (hr : Candidate m r) (ne : r ≠ 1) :
    ∃ p ∈ r.primeFactors, b.k^2 < p := by
  obtain ⟨⟨rp,rad⟩,_,hz⟩ := hr.resolve_left ne
  have kp := zero_lt_two.trans_le b.kLower
  have k : (2:ℝ) ≤ b.k := by exact_mod_cast b.kLower
  have kr : (0:ℝ) < b.k := Nat.cast_pos.mpr kp
  have rr : (1:ℝ) < r := by exact_mod_cast rp
  have rl := log_pos rr
  have rp' := zero_lt_one.trans rr
  have ml : 0 < log (m:ℝ) := by linarith only [b.logLarge big]
  have comp := (div_le_div_iff₀ (by positivity) (by positivity)).mp hz
  have zz := log_le_log (by positivity) comp
  rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity),
    log_rpow ml,one_mul,log_mul (by positivity) (by positivity),
    log_sqrt rp'.le, log_pow] at zz
  push_cast at zz
  have low : 0.4*log (log m) ≤ 2.5*log r := by
    linarith only [zz,log_le_self rl.le,log_nonneg (by norm_num : (1:ℝ) ≤ 100),
      log_nonneg (by norm_num : (1:ℝ) ≤ 20)]
  by_contra! all
  have cap := radical b.k r kp all rad
  have bd := log_le_log rp' (show (r:ℝ) ≤ 8*((b.k:ℝ)^2)^(b.k^2) by exact_mod_cast cap)
  rw [log_mul (by norm_num) (by positivity), log_pow, log_pow] at bd
  push_cast at bd
  have up := mul_le_mul_of_nonneg_left b.kLog.le (sq_nonneg (b.k:ℝ))
  nlinarith only [b.scaleStrong big, k, bd, up, low,
    log_le_self (by norm_num : (0:ℝ) ≤ 8)]

/-- A single prime can be used for all endpoints of all labels. -/
def Allowed (v : ℕ) : Prop :=
  v = 1 ∨ v.Prime ∧ (11 * 2^4079 : ℕ)^2 < v

theorem allowed (h : Allowed v) : Reserved (11 * 2^4079) v := by
  rcases h with h|⟨p,big⟩
  · exact Or.inl h
  · exact Or.inr ⟨p,lt_of_le_of_lt (by decide +kernel) big⟩

def Matches (r v : ℕ) : Prop :=
  v ∣ r ∧ (v = 1 ↔ r = 1)

theorem choosePrime (big : Family.threshold (Family.exponent 4083 4079) ≤ m)
    (hr : Candidate m r) :
    ∃ v, Allowed v ∧ Matches r v ∧ (v:ℝ) ≤ exp ((log m)^(0.4:ℝ)) := by
  by_cases one : r = 1
  · refine ⟨1,Or.inl rfl,⟨one_dvd _,iff_of_true rfl one⟩,?_⟩
    rw [Nat.cast_one]
    apply one_le_exp
    have ml : 0 < log (m:ℝ) := by
      have l := (chosen 1 (Or.inl rfl)).logLarge big
      linarith only [l]
    positivity
  let b := chosen 1 (Or.inl rfl)
  obtain ⟨p,hp,e⟩ := largeFactor b big hr one
  rw [b.size] at e
  have pp := Nat.prime_of_mem_primeFactors hp
  have d := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨⟨rp,_⟩,upper,_⟩ := hr.resolve_left one
  exact ⟨p,Or.inr ⟨pp,e⟩,⟨d,iff_of_false pp.ne_one one⟩,
    (Nat.cast_le.mpr (Nat.le_of_dvd (zero_lt_one.trans rp) d)).trans upper⟩

theorem filter_mean (matchPrime : Matches r v) {x : ℝ} (source : mean r x) :
    mean v x := by
  apply le_trans _ source
  have sub : moduli v x ⊆ moduli r x := by
    intro q hq
    obtain ⟨bounds,disj⟩ := memModuli.mp hq
    refine memModuli.mpr ⟨bounds,?_⟩
    rcases disj with e|ne
    · exact Or.inl (matchPrime.2.mp e)
    · exact Or.inr fun d => ne (matchPrime.1.trans d)
  refine sum_le_sum_of_subset_of_nonneg sub ?_
  intro q hq _
  exact (abs_nonneg _).trans
    (BV.unit x (memModuli.mp hq).1.1 (Nat.coprime_one_left q))

/-- Uniform mean required from the character argument, before choosing forms.
At r > 1 this omits exactly the multiples of the exceptional conductor. -/
def Distribution (m r : ℕ) : Prop :=
  ∀ y : ℝ, 0 < y → log m / 2 ≤ log y → log y ≤ 2*log m → mean r y

theorem toEndpoint (big : Family.threshold (Family.exponent 4083 4079) ≤ m)
    (matchPrime : Matches r v) (src : Distribution m r) {i : ℕ}
    (hi : i ∈ range b.k) {c : ℝ} (l : 1 ≤ c) (u : c ≤ 3) :
    mean v (x b m i c) := by
  have mp : 0 < m := by have := Forms.large big; omega
  have xp := endpoint b mp
  obtain ⟨xl,xu⟩ := endpointBounds b big hi l u
  refine filter_mean matchPrime (src _ (xp.trans_le xl)
    ((half b big).le.trans (log_le_log xp xl)) ?_)
  have dp : (0:ℝ) < b.D := Nat.cast_pos.mpr (denominator b)
  have high := log_le_log (xp.trans_le xl) xu
  rw [log_mul (by positivity) xp.ne'] at high
  have sm : V b m ≤ log m := by
    apply log_le_log xp
    rw [X,div_le_iff₀ dp,mul_comm (m:ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (show b.S ≤ b.D by have := b.dp; omega)) (by positivity)
  have lg : 1 ≤ V b m := (baseHeight b big).vp
  have lt := (workingD b big).trans_le (rpow_le_self_of_one_le lg (by norm_num))
  change _ ≤ _ + V b m at high
  linarith only [sm,lt,high]

#print axioms choosePrime
#print axioms filter_mean
#print axioms toEndpoint
end Gap287.G41.Reservation
