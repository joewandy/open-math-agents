import G41Residues

/-! Explicit budgets for the small CRT and the exclusions at each successive label.
A factorial count bounds the reciprocal sum without any prime asymptotic. -/
namespace Gap287.G41.Setup
open Finset
set_option maxHeartbeats 1000000

variable {k p n x L : ℕ} {P : Finset ℕ}

def small (k : ℕ) := (Icc 2 (2*k)).filter Nat.Prime
def digits (k p : ℕ) := (k-1)/(p-1) + 1
def B (k : ℕ) := ∏ p ∈ small k, p^(digits k p)

theorem primePowers {f : ℕ → ℕ} (pr : ∀ p ∈ P, Nat.Prime p)
    (each : ∀ p ∈ P, p^(f p) ∣ n) : (∏ p ∈ P, p^(f p)) ∣ n := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P fresh ih =>
    have pp := pr p (mem_insert_self ..)
    have cop : (p^(f p)).Coprime (∏ q ∈ P, q^(f q)) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact Nat.coprime_pow_primes _ _ pp (pr q (mem_insert_of_mem hq))
        (fun e => fresh (e.symm ▸ hq))
    rw [prod_insert fresh]
    exact cop.mul_dvd_of_dvd_of_dvd (each p (mem_insert_self ..))
      (ih (fun _ h => pr _ (mem_insert_of_mem h)) (fun _ h => each _ (mem_insert_of_mem h)))

theorem factorialPart (pr : ∀ p ∈ P, Nat.Prime p) (x : ℕ) :
    (∏ p ∈ P, p^(x/p)) ∣ x.factorial := by
  apply primePowers pr
  intro p hp
  rw [(pr p hp).pow_dvd_iff_le_factorization x.factorial_pos.ne',
    Nat.factorization_factorial (pr p hp) (by omega : Nat.log p x < Nat.log p x + 2)]
  have h := single_le_sum (s := Ico 1 (Nat.log p x + 2))
    (f := fun j => x / p^j) (fun _ _ => Nat.zero_le _)
    (mem_Ico.mpr (by omega : 1 ≤ 1 ∧ 1 < Nat.log p x + 2))
  simpa only [pow_one] using h

theorem smallSpec (hp : p ∈ small k) : p.Prime ∧ p ≤ 2*k :=
  ⟨(mem_filter.mp hp).2,(mem_Icc.mp (mem_filter.mp hp).1).2⟩

theorem smallPos (k : ℕ) : 0 < B k :=
  prod_pos fun _ hp => pow_pos (smallSpec hp).1.pos _

theorem digitBound (hp : p ∈ small k) : digits k p ≤ 2*(2*k/p) := by
  obtain ⟨pp,le⟩ := smallSpec hp
  have two := pp.two_le
  have positive : 1 ≤ 2*k/p := (Nat.le_div_iff_mul_le pp.pos).mpr (by simpa)
  have h := (Nat.lt_mul_div_succ (2*k) pp.pos).trans_le (Nat.mul_le_mul_left p
    (show 2*k/p+1 ≤ 2*(2*k/p) by omega))
  have w := Nat.mul_le_mul_right (2*k/p) (show p ≤ 2*(p-1) by omega)
  unfold digits
  apply Nat.succ_le_of_lt
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  linarith only [h,w,Nat.sub_le k 1]

theorem smallBound (hk : 2 ≤ k) : B k ≤ k^(8*k) := by
  have low := factorialPart (P := small k) (fun _ h => (smallSpec h).1) (2*k)
  calc
    _ ≤ ∏ p ∈ small k, (p^(2*k/p))^2 := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      rw [← pow_mul, mul_comm (2*k/p)]
      exact Nat.pow_le_pow_right (smallSpec hp).1.pos (digitBound hp)
    _ ≤ ((2*k).factorial)^2 := by
      rw [prod_pow]
      exact Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.factorial_pos _) low) _
    _ ≤ ((k^2)^(2*k))^2 := by
      have two : 2*k ≤ k^2 := by nlinarith
      exact Nat.pow_le_pow_left ((Nat.factorial_le_pow _).trans
        (Nat.pow_le_pow_left two _)) _
    _ = _ := by rw [← pow_mul,← pow_mul]; congr 1; ring

def middle (k : ℕ) := (Ioc (2*k) (k^5)).filter Nat.Prime
def high (k L x : ℕ) := (insert x L.primeFactors).filter fun p => p.Prime ∧ k^5 < p
def forbid (k L x : ℕ) := middle k ∪ high k L x

theorem middleSize (k : ℕ) : (middle k).card ≤ k^5 := by
  apply (card_le_card (show middle k ⊆ Ioc (2*k) (k^5) from filter_subset ..)).trans
  rw [Nat.card_Ioc]
  exact Nat.sub_le ..

theorem middleRecip (hk : 2 ≤ k) : ∑ p ∈ middle k, 1/(p:ℝ) ≤ 7 := by
  let z := k^6
  have zp : 0 < z := by unfold z; positivity
  have info (p : ℕ) (hp : p ∈ middle k) : p.Prime ∧ k ≤ p :=
    ⟨(mem_filter.mp hp).2, by have := (mem_Ioc.mp (mem_filter.mp hp).1).1; omega⟩
  have sum : ∑ p ∈ middle k, z/p ≤ 6*z := by
    apply (Nat.pow_le_pow_iff_right hk).mp
    rw [← prod_pow_eq_pow_sum, pow_mul]
    have step := factorialPart (P := middle k) (fun _ h => (info _ h).1) z
    apply le_trans _ ((Nat.le_of_dvd z.factorial_pos step).trans (Nat.factorial_le_pow z))
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p h =>
      Nat.pow_le_pow_left (info p h).2 _
  have add : ∑ p ∈ middle k, (z/p+1) ≤ 7*z := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    have c : (middle k).card ≤ z :=
      (middleSize k).trans (Nat.pow_le_pow_right (by omega) (by decide))
    omega
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < z by exact_mod_cast zp)
  rw [mul_sum]
  apply le_trans _ (show ∑ p ∈ middle k, ((z/p+1:ℕ):ℝ) ≤ (z:ℝ)*7 by
    exact_mod_cast add.trans (Nat.mul_comm 7 z).le)
  apply sum_le_sum
  intro p hp
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by exact_mod_cast (info p hp).1.pos),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ z (info p hp).1.pos).le

theorem highSize (hk : 10000 ≤ k) (lp : 0 < L) (cap : L ≤ k^(902*k^3)) (x : ℕ) :
    (high k L x).card ≤ k^5 := by
  have count : L.primeFactors.card ≤ 902*k^3*k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [mul_comm (902*k^3),pow_mul]
    apply le_trans _ (cap.trans (Nat.pow_le_pow_left (show k < 2^k from Nat.lt_two_pow_self).le _))
    apply le_trans _ (Nat.le_of_dvd lp (Nat.prod_primeFactors_dvd _))
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le
  have sub : high k L x ⊆ insert x L.primeFactors := filter_subset ..
  have large := Nat.mul_le_mul_right (k^4) hk
  have f : 0 < k^4 := by positivity
  rw [← pow_succ',show 4+1=5 by decide] at large
  have eq : 902*k^3*k = 902*k^4 := by ring
  exact (card_le_card sub).trans ((card_insert_le ..).trans (by omega))

theorem highRecip (hk : 10000 ≤ k) (lp : 0 < L) (cap : L ≤ k^(902*k^3)) (x : ℕ) :
    ∑ p ∈ high k L x, 1/(p:ℝ) ≤ 1 := by
  have cost := highSize hk lp cap x
  have kp : (0:ℝ) < ↑(k^5:ℕ) := by positivity
  apply (sum_le_card_nsmul _ _ (1/(↑(k^5:ℕ):ℝ)) ?_).trans
  · rw [nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_one kp]
    exact_mod_cast cost
  intro p hp
  exact one_div_le_one_div_of_le kp (by exact_mod_cast (mem_filter.mp hp).2.2.le)

theorem limits (hk : 10000 ≤ k) (lp : 0 < L) (cap : L ≤ k^(902*k^3)) (x : ℕ) :
    (forbid k L x).card < k^6 ∧ (∑ p ∈ forbid k L x, 1/(p:ℝ)) ≤ 9 := by
  constructor
  · apply (card_union_le ..).trans_lt
    have h := Nat.mul_le_mul_right (k^5) hk
    have kp : 0 < k^5 := by positivity
    rw [← pow_succ',show 5+1=6 by decide] at h
    have e := highSize hk lp cap x
    have b := middleSize k
    omega
  · have dis : Disjoint (middle k) (high k L x) := by
      apply disjoint_left.mpr
      intro p a b
      exact (mem_filter.mp b).2.2.not_ge (mem_Ioc.mp (mem_filter.mp a).1).2
    rw [forbid,sum_union dis]
    linarith only [middleRecip (show 2 ≤ k by omega),highRecip hk lp cap x]

theorem forbidSpec (hk : 10000 ≤ k) (hp : p ∈ forbid k L x) :
    p.Prime ∧ 2*k < p := by
  rcases mem_union.mp hp with h|h
  · exact ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).1⟩
  have e := (mem_filter.mp h).2
  have top : 2*k ≤ k^5 := (show 2*k ≤ k^2 by nlinarith).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  exact ⟨e.1, top.trans_lt e.2⟩

theorem inForbid (pr : p.Prime) (above : 2*k < p)
    (test : p ≤ k^5 ∨ p = x ∨ p ∈ L.primeFactors) : p ∈ forbid k L x := by
  rcases le_or_gt p (k^5) with small|big
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨above,small⟩,pr⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_insert.mpr (test.resolve_left big.not_ge),pr,big⟩)

#print axioms primePowers
#print axioms factorialPart
#print axioms smallSpec
#print axioms smallPos
#print axioms digitBound
#print axioms smallBound
#print axioms middleSize
#print axioms middleRecip
#print axioms highSize
#print axioms highRecip
#print axioms limits
#print axioms forbidSpec
#print axioms inForbid
end Gap287.G41.Setup
