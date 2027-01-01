import G41LowDigits

/-! The common modulus uses each large prime to one more than the order
on its unique edge. Both size estimates follow from unordered edge counts. -/
namespace Gap287.G41.Setup
open Finset
set_option maxHeartbeats 1300000

def bigPrimes (k : ℕ) (h : ℕ → ℕ) :=
  (book k h).primeFactors.filter fun p => 2*k < p
def primes (k : ℕ) (h : ℕ → ℕ) := small k ∪ bigPrimes k h
def level (k : ℕ) (h : ℕ → ℕ) (p : ℕ) :=
  if p ≤ 2*k then k else (book k h).factorization p + 1
def D (k : ℕ) (h : ℕ → ℕ) := ∏ p ∈ primes k h, p^(level k h p)

variable {k p v : ℕ} {h : ℕ → ℕ} {e : ℕ × ℕ}

theorem bigSpec (hp : p ∈ bigPrimes k h) : p.Prime ∧ 2*k < p ∧ p ∣ book k h ∧
    0 < (book k h).factorization p := by
  obtain ⟨mem,above⟩ := mem_filter.mp hp
  obtain ⟨pp,d,nz⟩ := Nat.mem_primeFactors.mp mem
  have val : 1 ≤ (book k h).factorization p :=
    (pp.pow_dvd_iff_le_factorization nz).mp (by simpa)
  exact ⟨pp,above,d,val⟩

theorem edgeAt (hp : p ∈ bigPrimes k h) : ∃ e ∈ edges k, p ∣ diff h e :=
  ((Nat.prime_iff.mp (bigSpec hp).1).dvd_finsetProd_iff (diff h)).mp (bigSpec hp).2.2.1

theorem bookOrder (hk : 10000 ≤ k) (div : 11 ∣ k) (ok : Partial k v k h)
    (hp : p ∈ bigPrimes k h) (he : e ∈ edges k) (pd : p ∣ diff h e) :
    (book k h).factorization p = (diff h e).factorization p := by
  obtain ⟨pr,large,_⟩ := bigSpec hp
  have uniq := (ok.separated _ pr large _ he pd).2.2
  unfold book
  rw [Nat.factorization_prod_apply (fun _ f => (edgeBound hk div le_rfl ok f).1.ne')]
  exact sum_eq_single_of_mem e he fun f hf ne =>
    Nat.factorization_eq_zero_of_not_dvd fun dv => ne (uniq f hf dv)

theorem bigOn (hk : 10000 ≤ k) (div : 11 ∣ k) (ok : Partial k v k h)
    (pr : p.Prime) (above : 2*k < p) (he : e ∈ edges k) (pd : p ∣ diff h e) :
    p ∈ bigPrimes k h :=
  mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨pr,dividesBook he pd,(bookBudget hk div le_rfl ok).1.ne'⟩,above⟩

theorem largeInfo (ok : Partial k v k h) (hp : p ∈ bigPrimes k h) : k^5 < p ∧ p ≠ v := by
  obtain ⟨e,he,hd⟩ := edgeAt hp
  have t := ok.separated _ (bigSpec hp).1 (bigSpec hp).2.1 _ he hd
  exact ⟨t.1,t.2.1⟩

theorem pr (hp : p ∈ primes k h) : p.Prime := by
  rcases mem_union.mp hp with s|l
  · exact (smallSpec s).1
  exact (bigSpec l).1

theorem dPos (k : ℕ) (h : ℕ → ℕ) : 0 < D k h :=
  prod_pos fun _ hp => pow_pos (pr hp).pos _

theorem dividesD (hp : p ∈ primes k h) : p^(level k h p) ∣ D k h :=
  dvd_prod_of_mem (fun p => p^(level k h p)) hp

theorem onD (pp : p.Prime) (pd : p ∣ D k h) : p ∈ primes k h := by
  obtain ⟨q,hq,d⟩ := ((Nat.prime_iff.mp pp).dvd_finsetProd_iff
    (fun q => q^(level k h q))).mp pd
  have eq := ((Nat.dvd_prime (pr hq)).mp (pp.dvd_of_dvd_pow d)).resolve_left pp.ne_one
  exact eq.symm ▸ hq

theorem factorD (k : ℕ) (h : ℕ → ℕ) :
    D k h = (∏ p ∈ small k, p^k) *
      ∏ p ∈ bigPrimes k h, p^((book k h).factorization p + 1) := by
  have dis : Disjoint (small k) (bigPrimes k h) := disjoint_left.mpr fun p hp hq =>
    (bigSpec hq).2.1.not_ge (smallSpec hp).2
  rw [D,primes,prod_union dis]
  congr 1
  · exact prod_congr rfl fun p hp => by rw [level, if_pos (smallSpec hp).2]
  exact prod_congr rfl fun p hp => by rw [level, if_neg (bigSpec hp).2.1.not_ge]

theorem upperD (hk : 10000 ≤ k) (div : 11 ∣ k) (ok : Partial k v k h) :
    D k h < k^(1000*k^3) := by
  have kp : 1 < k := by omega
  obtain ⟨lp,top⟩ := bookBudget hk div le_rfl ok
  have first : (∏ p ∈ small k, p^k) ≤ k^(4*k^2) := by
    have size : (small k).card ≤ 2*k := by
      apply (card_le_card (show small k ⊆ Icc 2 (2*k) from filter_subset ..)).trans
      rw [Nat.card_Icc]
      omega
    have low : 2*k ≤ k^2 := by nlinarith
    apply le_trans (prod_le_pow_card _ _ ((k^2)^k) (fun p hp =>
      Nat.pow_le_pow_left ((smallSpec hp).2.trans low) k))
    apply le_trans (Nat.pow_le_pow_right (by positivity) size)
    rw [← pow_mul,← pow_mul,show 2*(k*(2*k)) = 4*k^2 by ring]
  have last : (∏ p ∈ bigPrimes k h, p^((book k h).factorization p+1)) ≤
      (book k h)^2 := by
    have part := primePowers (P := bigPrimes k h) (f := (book k h).factorization)
      (fun _ hp => (bigSpec hp).1) (fun p _ => Nat.ordProj_dvd (book k h) p)
    apply le_trans _ (Nat.pow_le_pow_left (Nat.le_of_dvd lp part) 2)
    rw [← prod_pow]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (bigSpec hp).1.pos (by have := (bigSpec hp).2.2.2; omega)
  rw [factorD]
  apply (Nat.mul_le_mul first (last.trans top)).trans_lt
  rw [← pow_add]
  apply Nat.pow_lt_pow_right kp
  have f := Nat.mul_le_mul_right (k^2) hk
  rw [← pow_succ',show 2+1=3 by decide] at f
  have h2 : 0 < k^2 := by positivity
  omega

theorem manyPrimes (hk : 10000 ≤ k) (div : 11 ∣ k) (ok : Partial k v k h) :
    (edges k).card ≤ (bigPrimes k h).card := by
  choose! f hf using fun e (he : e ∈ edges k) => hasLarge hk div ok he
  apply card_le_card_of_injOn f
  · intro e he
    exact bigOn hk div ok (hf e he).1 (hf e he).2.1 he (hf e he).2.2
  intro a ha b hb eq
  obtain ⟨pr,above,d⟩ := hf b hb
  exact (ok.separated _ pr above _ hb d).2.2 a ha (eq ▸ (hf a ha).2.2)

theorem lowerD (hk : 10000 ≤ k) (div : 11 ∣ k) (ok : Partial k v k h) :
    k^(k^2) ≤ D k h := by
  have many := manyPrimes hk div ok
  have eq := edgeCount k
  have h2 : 2*k ≤ k^2 := by nlinarith
  have count : k^2 ≤ 5*(bigPrimes k h).card := by omega
  rw [factorD]
  apply le_trans _ (Nat.le_mul_of_pos_left _ (show 0 < ∏ p ∈ small k, p^k from
    prod_pos fun _ hp => pow_pos (smallSpec hp).1.pos _))
  apply le_trans (Nat.pow_le_pow_right (by omega) count)
  rw [pow_mul,← prod_const]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  exact fun _ hp => (largeInfo ok hp).1.le.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)

theorem fits (hk : 10000 ≤ k) (div : 11 ∣ k) (ok : Partial k v k h) :
    17*S k < D k h := by
  have upper : S k < k^(902*k) := (Nat.le_mul_of_pos_left _ (by decide : 0 < 11)).trans_lt
    (sizeS hk).2
  have s : 0 < S k := (sizeS hk).1
  have cmp : 17*S k < k*k^(902*k) :=
    (Nat.mul_lt_mul_of_pos_right (by omega : 17 < k) s).trans_le
      (Nat.mul_le_mul_left k upper.le)
  rw [← pow_succ'] at cmp
  exact cmp.trans_le ((Nat.pow_le_pow_right (by omega) (by nlinarith : 902*k+1 ≤ k^2)).trans
    (lowerD hk div ok))

#print axioms bigSpec
#print axioms edgeAt
#print axioms bookOrder
#print axioms bigOn
#print axioms largeInfo
#print axioms pr
#print axioms dPos
#print axioms dividesD
#print axioms onD
#print axioms factorD
#print axioms upperD
#print axioms manyPrimes
#print axioms lowerD
#print axioms fits
end Gap287.G41.Setup
