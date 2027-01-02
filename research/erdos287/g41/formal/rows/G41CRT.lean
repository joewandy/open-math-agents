import G41Modulus

/-! Select the common intercept by CRT. At a large prime the last digit is
free to avoid the two incident endpoints and every other label. -/
namespace Gap287.G41.Setup
open Finset
set_option maxHeartbeats 1300000

variable {k v p u : ℕ} {h : ℕ → ℕ}

theorem liftDigit {A : ℕ} (ap : 0 < A) (more : k < p) (y : ℕ) (h : ℕ → ℕ) :
    ∃ x, A ∣ x+y ∧ ∀ i < k, ¬ A*p ∣ x+h i := by
  let s := A - y%A
  let bad := fun i => (range p).filter fun t => A*p ∣ (s+A*t)+h i
  have one (i : ℕ) : (bad i).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    obtain ⟨la,da⟩ := mem_filter.mp ha
    obtain ⟨lb,db⟩ := mem_filter.mp hb
    have r := (Nat.modEq_zero_iff_dvd.mpr da).trans (Nat.modEq_zero_iff_dvd.mpr db).symm
    have eq := Nat.ModEq.add_left_cancel' s (Nat.ModEq.add_right_cancel' (h i) r)
    exact (Nat.ModEq.mul_left_cancel' ap.ne' eq).eq_of_lt_of_lt
      (mem_range.mp la) (mem_range.mp lb)
  have total : ((range k).biUnion bad).card < (range p).card := by
    apply card_biUnion_le.trans_lt
    apply (sum_le_sum (fun i _ => one i)).trans_lt
    simpa using more
  obtain ⟨t,ht,ok⟩ := exists_mem_notMem_of_card_lt_card total
  refine ⟨s+A*t,?_,fun i hi bad' => ok (mem_biUnion.mpr
      ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨ht,bad'⟩⟩)⟩
  refine ⟨t+1+y/A,?_⟩
  have z := Nat.mod_add_div y A
  have lt := Nat.mod_lt y ap
  unfold s
  rw [Nat.mul_add,Nat.mul_succ]
  omega

def Rule (k : ℕ) (h : ℕ → ℕ) (p x : ℕ) : Prop :=
  if p ≤ 2*k then p^k ∣ x
  else (∀ e ∈ edges k, p ∣ diff h e → p^((book k h).factorization p) ∣ x+h e.1) ∧
    ∀ i < k, ¬p^((book k h).factorization p+1) ∣ x+h i

theorem residue (ok : Partial k v k h) (hp : p ∈ primes k h) :
    ∃ x, Rule k h p x := by
  rcases mem_union.mp hp with small|large
  · exact ⟨0,by rw [Rule,if_pos (smallSpec small).2]; exact dvd_zero _⟩
  obtain ⟨pp,above,_⟩ := bigSpec large
  obtain ⟨e,he,d⟩ := edgeAt large
  obtain ⟨x,base,free⟩ := liftDigit (A := p^((book k h).factorization p))
    (pow_pos pp.pos _) (by omega : k < p) (h e.1) h
  refine ⟨x,?_⟩
  rw [Rule,if_neg above.not_ge]
  refine ⟨?_,fun i hi => ?_⟩
  · intro f hf df
    rw [(ok.separated _ pp above _ he d).2.2 f hf df]
    exact base
  rw [pow_succ]
  exact free i hi

theorem ruleCongr {x y : ℕ} (hy : Rule k h p y) (eq : x ≡ y [MOD p^(level k h p)]) :
    Rule k h p x := by
  by_cases small : p ≤ 2*k
  · rw [level,if_pos small] at eq
    rw [Rule,if_pos small] at hy ⊢
    exact (eq.dvd_iff (dvd_refl _)).mpr hy
  rw [level,if_neg small] at eq
  rw [Rule,if_neg small] at hy ⊢
  refine ⟨fun e he hd => ?_, fun i hi => ?_⟩
  · exact ((eq.add_right _).dvd_iff (pow_dvd_pow _ (Nat.le_succ _))).mpr (hy.1 e he hd)
  exact fun dvd => hy.2 i hi (((eq.add_right _).dvd_iff (dvd_refl _)).mp dvd)

structure Intercept (k : ℕ) (h : ℕ → ℕ) (u : ℕ) : Prop where
  positive : 0 < u
  cap : u ≤ D k h
  rule : ∀ p ∈ primes k h, Rule k h p u

theorem intercept (ok : Partial k v k h) : ∃ u, Intercept k h u := by
  choose! r hr using fun p (hp : p ∈ primes k h) => residue ok hp
  let m := fun p => p^(level k h p)
  have nz : ∀ p ∈ primes k h, m p ≠ 0 := fun _ hp => (pow_pos (pr hp).pos _).ne'
  have pw : (↑(primes k h) : Set ℕ).Pairwise (Function.onFun Nat.Coprime m) :=
    fun p hp q hq ne => Nat.coprime_pow_primes _ _ (pr hp) (pr hq) ne
  let t := Nat.chineseRemainderOfFinset r m (primes k h) nz pw
  have lt : t.val < D k h := Nat.chineseRemainderOfFinset_lt_prod r m nz pw
  by_cases e : t.val = 0
  · refine ⟨D k h,dPos k h,le_rfl,fun p hp => ruleCongr (hr p hp) ?_⟩
    have eq : D k h ≡ t.val [MOD m p] := by
      rw [e]
      exact Nat.modEq_zero_iff_dvd.mpr (dividesD hp)
    exact eq.trans (t.property p hp)
  exact ⟨t.val,Nat.pos_of_ne_zero e,lt.le,fun p hp => ruleCongr (hr p hp) (t.property p hp)⟩

theorem smallRule (a : Intercept k h u) (hp : p ∈ small k) : p^k ∣ u := by
  have rule := a.rule p (mem_union_left _ hp)
  rwa [Rule,if_pos (smallSpec hp).2] at rule

theorem largeRule (a : Intercept k h u) (hp : p ∈ bigPrimes k h) :
    (∀ e ∈ edges k, p ∣ diff h e → p^((book k h).factorization p) ∣ u+h e.1) ∧
    ∀ i < k, ¬p^((book k h).factorization p+1) ∣ u+h i := by
  have rule := a.rule p (mem_union_right _ hp)
  rwa [Rule,if_neg (bigSpec hp).2.1.not_ge] at rule

#print axioms liftDigit
#print axioms residue
#print axioms ruleCongr
#print axioms intercept
#print axioms smallRule
#print axioms largeRule
end Gap287.G41.Setup
