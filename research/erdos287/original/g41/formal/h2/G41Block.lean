import G41Receipt
import G41Remainder

/-! Keep the forms in the prime witness long enough to apply the
factorial test with a larger numerator in the quotient. -/
noncomputable section
namespace Gap287.G41.Receipt
open Finset Real Setup
set_option maxHeartbeats 2700000

variable {M B : ℕ}

private lemma guard {c p : ℕ} (hp : p.Prime) (cp : 0 < c)
    (mpos : 0 < M) (mul : M < c*p) (small : 3*(c:ℝ)^2 < log (M:ℝ)) :
    G32.GoodPrime M p := by
  have pc : (0:ℝ) < c := by exact_mod_cast cp
  have pm : (0:ℝ) < M := by exact_mod_cast mpos
  have cc : c*c < M := by
    have v : (c:ℝ)*c < M := by
      linarith only [small, log_le_self pm.le, sq_nonneg (c:ℝ)]
    exact_mod_cast v
  have less : c < p := Nat.lt_of_mul_lt_mul_left (cc.trans mul)
  have mlt : M/p < c := (Nat.div_lt_iff_lt_mul hp.pos).mpr mul
  have hpow : c^(c+2) < M := by
    have v : (c:ℝ)^(c+2) < M := by
      rw [← log_lt_log_iff (by positivity) pm, log_pow]
      push_cast
      have e : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c from cp)
      nlinarith only [small,e,mul_le_mul_of_nonneg_left (log_le_self pc.le)
        (show (0:ℝ) ≤ (c:ℝ)+2 by positivity)]
    exact_mod_cast v
  have fac : (M/p).factorial ≤ c^c :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left mlt.le _).trans
      (Nat.pow_le_pow_right cp mlt.le))
  have f : (M/p).factorial * (M/p) < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := c)
    refine lt_of_le_of_lt ?_ (hpow.trans mul)
    rw [pow_succ, pow_succ, Nat.mul_comm c]
    exact Nat.mul_le_mul_right c (Nat.mul_le_mul fac mlt.le)
  exact ⟨hp, mul.trans (Nat.mul_lt_mul_of_pos_right less hp.pos), f⟩

theorem durable (b : Forms) {n i : ℕ} (big : cut ≤ M)
    (hi : i ∈ range b.k) (hn : n ∈ b.sample M)
    (prime : (b.T i n).Prime) (l : M ≤ B) (u : B ≤ 2*M) :
    G32.GoodPrime B (b.T i n) := by
  have top : Family.threshold (Family.exponent 4083 4079) ≤ B := big.trans l
  apply guard prime (b.cp i hi) (lt_trans (by decide) (Forms.large top)) _
    (b.tiny top hi).2
  rw [b.eqn i hi]
  have lo := (b.interval hn).1
  have cap : M ≤ b.S*M := by simpa using Nat.mul_le_mul_right M b.sp
  omega

def Block (M : ℕ) :=
  ∃ z p q : ℕ, 29970*M < 80001*z ∧ z+1 ≤ M ∧ p ∣ z ∧ q ∣ z+1 ∧
    ∀ B : ℕ, M ≤ B → B ≤ 2*M → G32.GoodPrime B p ∧ G32.GoodPrime B q

theorem pair (big : cut ≤ M) (bv : BV.Input) (me : Mertens.Input)
    (h : Arithmetic.Target M) : Block M := by
  have m := PairReturn.inputs bv me (chosenSpec 1 (Or.inl rfl)) big
    (Arithmetic.onClass big h) (PairReturn.unreserved _)
  obtain ⟨n,hn,_,hi,_,hj,pi,pj,z,lo,up,d,e⟩ := Forms.witness big m
  exact ⟨z,_,_,lo,up,d,e,fun _ l u =>
    ⟨durable _ big hi hn pi l u, durable _ big hj hn pj l u⟩⟩

#print axioms durable
#print axioms pair
end Gap287.G41.Receipt
