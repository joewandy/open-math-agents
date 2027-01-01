import G41PartnerSample
import G41Actual
import G41Return

/-! The open cutoff of the sieve and the strict roughness condition agree
on the genuine class. In fact X cannot be a seventeenth power of a prime,
since S supplies far too many factors of 11 for the denominator. -/
noncomputable section
namespace Gap287.G41.Rosser
open Finset Real Length
open scoped Classical
set_option maxHeartbeats 1800000

variable {b : Forms} {v i j M n p : ℕ}

theorem powerEleven (k : ℕ) (h : ℕ → ℕ) (kp : 10000 ≤ k) :
    (Setup.D k h).factorization 11 = k := by
  have pp : Nat.Prime 11 := by decide
  have side : 11 ≤ 2*k := by omega
  have mem : 11 ∈ Setup.primes k h :=
    mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.two_le,side⟩,pp⟩)
  rw [Setup.D,Nat.factorization_prod_apply (fun p hp =>
    pow_ne_zero _ (Setup.pr hp).ne_zero),sum_eq_single_of_mem 11 mem]
  · rw [Setup.level,if_pos side,Nat.factorization_pow]
    simp [pp.factorization]
  intro p hp ne
  apply Nat.factorization_eq_zero_of_not_dvd
  exact fun d => ne ((Nat.prime_dvd_prime_iff_eq pp (Setup.pr hp)).mp
    (pp.dvd_of_dvd_pow d)).symm

theorem boundaryImpossible (s : Setup.Genuine b v) (pp : p.Prime) :
    p^17 * b.D ≠ b.S*M := by
  intro e
  obtain ⟨kp,div,_⟩ := Setup.sizeFacts b.size
  have d : 11^(900*b.k) ∣ b.S := by
    rw [s.spacing,Setup.S,Setup.S₀]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd div _) _
  have q : Nat.Prime 11 := by decide
  have limit := (q.pow_dvd_iff_le_factorization
    (mul_ne_zero (pow_ne_zero 17 pp.ne_zero) (denominator b).ne_zero)).mp
      (show 11^(900*b.k) ∣ p^17 * b.D by rw [e];exact dvd_mul_of_dvd_left d _)
  rw [Nat.factorization_mul (pow_ne_zero _ pp.ne_zero) (denominator b).ne_zero,
    Finsupp.add_apply,s.modulus,powerEleven b.k b.h kp,Nat.factorization_pow,pp.factorization] at limit
  by_cases h : p = 11
  · simp [h] at limit
    omega
  simp [h] at limit
  omega

theorem noEqual (s : Setup.Genuine b v) (pp : p.Prime) (mp : 0 < M) :
    lg p ≠ directEnd*V b M := by
  intro eq
  have cp : (0:ℝ) < p := Nat.cast_pos.mpr pp.pos
  have hit : log ((p:ℝ)^17) = V b M := by
    rw [log_pow]
    push_cast
    unfold lg directEnd at eq
    linarith only [eq]
  have real := congrArg exp hit
  rw [exp_log (pow_pos cp _),V,exp_log (endpoint b mp)] at real
  rw [X,eq_div_iff (Nat.cast_pos.mpr (denominator b)).ne'] at real
  exact boundaryImpossible (M := M) s pp (by exact_mod_cast real)

theorem readyActual (s : Setup.Genuine b v) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hj : j ∈ range b.k) (hn : n ∈ b.sample M) :
    Ready (Setup.Z b.k) v (V b M) (b.T j n) := by
  have pos := logPower b big
  have low := (forms b big hj hn).1
  have nonzero : b.T j n ≠ 0 := by
    intro e
    rw [e,Nat.cast_zero,log_zero] at low
    exact pos.not_ge low
  refine ⟨nonzero,?_⟩
  intro p hp ne
  have pp := Nat.prime_of_mem_primeFactors hp
  have mp : 0 < M := by have := Forms.large big;omega
  refine ⟨?_,noEqual s pp mp⟩
  by_contra! le
  have wb := (s.primes pp).1.mpr ⟨(Nat.cast_le.mpr le).trans
    (Nat.floor_le (by unfold Setup.bound; positivity)),ne⟩
  have f : p ∣ Setup.F b j := dvd_mul_of_dvd_right wb _
  have c := ((s.changed hj).mp (mem_image_of_mem _ hn)).1.of_dvd f
  have d := Nat.dvd_of_mem_primeFactors hp
  have d' := Nat.modEq_zero_iff_dvd.mp (c.symm.trans (Nat.modEq_zero_iff_dvd.mpr d))
  apply pp.not_dvd_one
  rw [← (s.reduced hj).1.gcd_eq_one]
  exact Nat.dvd_gcd d' f

variable (a : Main.Data)

theorem actualDirect (s : Setup.Genuine a.b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M) (hj : j ∈ a.test.labels)
    (i : ℕ) (P : ℕ → ℝ) (d c : ℝ) (keep : Bool) (mark : ℕ → ℝ)
    (positive : ∀ n ∈ a.test.nodes, 0 ≤ mark n) :
    ∑ n ∈ a.test.nodes, Test.base a.test a.v P i n * mark n * (c * Test.rough a.v (a.b.T j n)) ≤
      (∑ n ∈ a.test.nodes, Test.base a.test a.v P i n * mark n *
        directWeight (Setup.Z a.b.k) v a.v d c keep (hit (a.b.T j n))) +
      ∑ n ∈ a.test.nodes, Test.base a.test a.v P i n * mark n * charge c v (a.b.T j n) :=
  directSample a.test (Setup.Z a.b.k) v (logPower a.b big) P i j d c keep mark
    (fun _ hn => readyActual s big hj hn) positive

theorem actualReverse (v : ℕ)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M) (hi : i ∈ a.test.labels)
    (w : ℕ → ℝ) (positive : ∀ n ∈ a.test.nodes, 0 ≤ w n) :
    ∑ n ∈ a.test.nodes, w n * Moment.one a.test i n ≤
      ∑ n ∈ a.test.nodes, w n * reverseWeight (Setup.Z a.b.k) v a.v (hit (a.b.T i n)) := by
  exact reverseSample a.test (Setup.Z a.b.k) v (logPower a.b big) i w
    (fun _ hn => (forms a.b big hi hn).1) positive

#print axioms powerEleven
#print axioms boundaryImpossible
#print axioms noEqual
#print axioms readyActual
#print axioms actualDirect
#print axioms actualReverse
end Gap287.G41.Rosser
