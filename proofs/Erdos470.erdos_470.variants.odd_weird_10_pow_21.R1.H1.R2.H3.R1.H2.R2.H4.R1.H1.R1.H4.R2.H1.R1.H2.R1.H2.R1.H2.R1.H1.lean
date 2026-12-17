import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @joewandy
-- Statement from Left to Solve PR 251428.
-- The growing interval from 315*p*q was suggested in H3 note 2677917 and H4 note 2677902.
-- The proof below gives explicit arithmetic bounds without a size cutoff.

/-
# Seven-prime cases of the odd weird number bound

An interval of subset sums of the divisors of 315*p*q grows by adjoining
prime factors. The short sums below that interval are treated separately.
-/

namespace Odd315

open Finset

/-- The allowed sums of distinct divisors of 315. -/
def Digit (x : ℕ) : Prop :=
  x ≤ 624 ∧ x ≠ 2 ∧ x ≠ 307 ∧ x ≠ 310 ∧ x ≠ 311 ∧ x ≠ 312 ∧
  x ≠ 313 ∧ x ≠ 314 ∧ x ≠ 317 ∧ x ≠ 622

instance digitDec (x : ℕ) : Decidable (Digit x) := by
  unfold Digit
  infer_instance

/-- A bit mask of subset sums, including the empty subset. -/
def masks : List ℕ → ℕ
  | [] => 1
  | d :: ds => let t := masks ds; t ||| (t <<< d)

lemma masks_sound {ds : List ℕ} (hd : ds.Nodup) {x : ℕ} (hx : (masks ds).testBit x) :
    ∃ A ⊆ ds.toFinset, ∑ z ∈ A, z = x := by
  induction ds generalizing x with
  | nil =>
    have : x = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hx
    exact ⟨∅, empty_subset _, by simp [this]⟩
  | cons d ds ih =>
    obtain ⟨hnot, hds⟩ := List.nodup_cons.mp hd
    rw [masks, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hx
    rw [List.toFinset_cons]
    rcases hx with h | h
    · obtain ⟨A, hA, hs⟩ := ih hds h
      exact ⟨A, hA.trans (subset_insert _ _), hs⟩
    · obtain ⟨hle, hbit⟩ := Bool.and_eq_true _ _ |>.mp h
      have hdx := of_decide_eq_true hle
      obtain ⟨A, hA, hs⟩ := ih hds hbit
      have hdA : d ∉ A := fun hm => hnot (List.mem_toFinset.mp (hA hm))
      exact ⟨insert d A, insert_subset_insert d hA, by rw [sum_insert hdA, hs]; omega⟩

/-- Subset sums in the full set of divisors. -/
def Reach (n x : ℕ) : Prop := ∃ A ⊆ n.divisors, ∑ z ∈ A, z = x

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma digit_reach {x : ℕ} (hx : Digit x) : Reach 315 x := by
  let ds : List ℕ := [1,3,5,7,9,15,21,35,45,63,105,315]
  have h : ∀ i : Fin 625, Digit i → (masks ds).testBit i := by
    decide +kernel
  obtain ⟨A,hA,hs⟩ := masks_sound (ds := ds) (by decide +kernel)
    (h ⟨x, Nat.lt_succ_of_le hx.1⟩ hx)
  have hb : ds.toFinset ⊆ Nat.divisors 315 := by decide +kernel
  exact ⟨A, hA.trans hb, hs⟩

lemma Reach.of_dvd {m n x : ℕ} (hx : Reach m x) (hd : m ∣ n) (hn : n ≠ 0) :
    Reach n x := by
  obtain ⟨A, hA, hs⟩ := hx
  exact ⟨A, hA.trans (Nat.divisors_subset_of_dvd hn hd), hs⟩

/-- The first summand uses divisors free of t. The second uses multiples of t. -/
lemma splice {u v t x y : ℕ} (ht : 0 < t) (hn : 0 < v)
    (hnd : ¬ t ∣ u) (hu : u ∣ v) (hx : Reach u x) (hy : Reach v y) :
    Reach (t * v) (x + t * y) := by
  obtain ⟨A, hA, hAx⟩ := hx
  obtain ⟨B, hB, hBy⟩ := hy
  have hd : Disjoint A (B.image (t * ·)) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨b, _, rfl⟩ := mem_image.mp hz'
    exact hnd ((dvd_mul_right t b).trans (Nat.dvd_of_mem_divisors (hA hz)))
  refine ⟨A ∪ B.image (t * ·), union_subset ?_ ?_, ?_⟩
  · exact hA.trans (Nat.divisors_subset_of_dvd (by positivity)
      (hu.trans (dvd_mul_left _ _)))
  · intro z hz
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul dvd_rfl (Nat.dvd_of_mem_divisors (hB hb)),
      by positivity⟩
  · rw [sum_union hd, sum_image, hAx, ← Finset.mul_sum, hBy]
    exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left ht he

lemma two_digits {p i j : ℕ} (hp : 315 < p) (hi : Digit i) (hj : Digit j) :
    Reach (p * 315) (i + p * j) :=
  splice (by omega) (by decide) (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    dvd_rfl (digit_reach hi) (digit_reach hj)

end Odd315

/- Prime bounds and excess of the divisor sum for abundant numbers with fixed factor 315. -/

namespace Odd315

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/60e2c268c5feb06f8f4ae2a4139a1a116d287a24/proofs/oeis-a336687.lean#L167-L180 (via LTS Wiki)
-- Specialize the geometric estimate to consecutive coefficients, directly by induction.
private theorem sigma315PrimeCap {p u : ℕ} (hp : p.Prime) (hu : u < p) (a : ℕ) :
    σ 1 (p ^ a) * u ≤ p ^ a * (u + 1) := by
  rw [sigma_one_apply_prime_pow hp]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.add_mul, Nat.mul_succ, add_comm, pow_succ]
    exact Nat.add_le_add_left (ih.trans (Nat.mul_le_mul_left _ hu)) _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/60e2c268c5feb06f8f4ae2a4139a1a116d287a24/proofs/Erdos470.erdos_470.variants.odd_weird_prime_div.R2.H2.R1.H1.lean#L412-L412 (via LTS Wiki)
-- Compute from the three prime powers, avoiding enumeration of the divisors.
private theorem sigma315Value : σ 1 315 = 624 := by
  change σ 1 (3 ^ 2 * 5 ^ 1 * 7 ^ 1) = 624
  rw [isMultiplicative_sigma.map_mul_of_coprime
        (show Nat.Coprime (3 ^ 2 * 5 ^ 1) (7 ^ 1) by decide),
      isMultiplicative_sigma.map_mul_of_coprime
        (show Nat.Coprime (3 ^ 2) (5 ^ 1) by decide),
      sigma_one_apply_prime_pow (show Nat.Prime 3 by decide),
      sigma_one_apply_prime_pow (show Nat.Prime 5 by decide),
      sigma_one_apply_prime_pow (show Nat.Prime 7 by decide)]
  decide

theorem sigma315Factor {p q r s : ℕ} (a b c d : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp0 : 347 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    σ 1 (315 * (p^a * q^b * r^c * s^d)) =
      624 * (σ 1 (p^a) * σ 1 (q^b) * σ 1 (r^c) * σ 1 (s^d)) := by
  have hbase : Nat.Coprime 315 (p^a * q^b * r^c * s^d) := by
    have hcop {t : ℕ} (ht : t.Prime) (hlt : 315 < t) (e : ℕ) : Nat.Coprime 315 (t^e) :=
      (Nat.coprime_of_lt_prime (by decide) hlt ht).symm.pow_right e
    exact (((hcop hp (by omega) a).mul_right (hcop hq (by omega) b)).mul_right
      (hcop hr (by omega) c)).mul_right (hcop hs (by omega) d)
  have hlast : Nat.Coprime (p^a * q^b * r^c) (s^d) :=
    ((Nat.coprime_pow_primes a d hp hs (by omega)).mul_left
      (Nat.coprime_pow_primes b d hq hs (by omega))).mul_left
      (Nat.coprime_pow_primes c d hr hs hrs.ne)
  have hmid : Nat.Coprime (p^a * q^b) (r^c) :=
    (Nat.coprime_pow_primes a c hp hr (by omega)).mul_left
      (Nat.coprime_pow_primes b c hq hr hqr.ne)
  rw [isMultiplicative_sigma.map_mul_of_coprime hbase, sigma315Value,
    isMultiplicative_sigma.map_mul_of_coprime hlast,
    isMultiplicative_sigma.map_mul_of_coprime hmid,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_pow_primes a b hp hq hpq.ne)]

/-- If b = 1 the q factor has exact ratio (q+1)/q. This permits the sharper choice v = q. -/
theorem sigma315Cap {p q r s : ℕ} (a b c d : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp0 : 347 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (u v w x t : ℕ) (hu : u < p) (hv : v < q ∨ (v = q ∧ b = 1)) (hw : w < r) (hx : x < s)
    (hpos : 0 < u * v * w * x)
    (hnum : 624 * ((u+1) * (v+1) * (w+1) * (x+1)) ≤ t * (u*v*w*x)) :
    σ 1 (315 * (p^a * q^b * r^c * s^d)) ≤ t * (p^a * q^b * r^c * s^d) := by
  have hq' : σ 1 (q^b) * v ≤ q^b * (v + 1) := by
    rcases hv with h | ⟨he, hb⟩
    · exact sigma315PrimeCap hq h b
    · rw [he, hb, sigma_one_apply_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_one,
        pow_zero, pow_one, add_comm 1 q, mul_comm]
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [sigma315Factor a b c d hp hq hr hs hp0 hpq hqr hrs]
  calc
    _ = 624 * ((σ 1 (p^a) * u) * (σ 1 (q^b) * v) *
          (σ 1 (r^c) * w) * (σ 1 (s^d) * x)) := by ac_rfl
    _ ≤ 624 * ((p^a * (u+1)) * (q^b * (v+1)) *
          (r^c * (w+1)) * (s^d * (x+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (sigma315PrimeCap hp hu a) hq')
        (sigma315PrimeCap hr hw c)) (sigma315PrimeCap hs hx d))
    _ = 624 * ((u+1) * (v+1) * (w+1) * (x+1)) * (p^a * q^b * r^c * s^d) := by ac_rfl
    _ ≤ t * (u*v*w*x) * (p^a * q^b * r^c * s^d) := Nat.mul_le_mul_right _ hnum
    _ = _ := by ac_rfl

theorem primeBounds {p q r s a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp0 : 347 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : (315 * (p^a * q^b * r^c * s^d)).Abundant) :
    p ≤ 418 ∧ q ≤ 449 ∧ r ≤ 527 ∧ s ≤ 1097 ∧ (373 ≤ p → s ≤ 660) ∧
    (σ 1 (315 * (p^a * q^b * r^c * s^d)) - 2 * (315 * (p^a * q^b * r^c * s^d))) % 12 = 6 ∧
    (σ 1 (315 * (p^a * q^b * r^c * s^d)) - 2 * (315 * (p^a * q^b * r^c * s^d))) ≤
      10 * (p^a * q^b * r^c * s^d) := by
  have hab : 630 * (p^a * q^b * r^c * s^d) < σ 1 (315 * (p^a * q^b * r^c * s^d)) := by
    rw [sigma_one_apply, show (630 : ℕ) = 2 * 315 by decide, Nat.mul_assoc]
    exact Nat.abundant_iff_sum_divisors.mp h
  have cap := sigma315Cap a b c d hp hq hr hs hp0 hpq hqr hrs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hbig
    exact hab.not_ge (cap 418 418 418 418 630 (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide))
  · by_contra hbig
    exact hab.not_ge (cap 346 449 449 449 630 hp0 (by omega) (by omega) (by omega)
      (by decide) (by decide))
  · by_contra hbig
    exact hab.not_ge (cap 346 346 527 527 630 hp0 (by omega) (by omega) (by omega)
      (by decide) (by decide))
  · by_contra hbig
    exact hab.not_ge (cap 346 346 346 1097 630 hp0 (by omega) (by omega) (by omega)
      (by decide) (by decide))
  · intro h373
    by_contra hbig
    exact hab.not_ge (cap 372 372 372 660 630 h373 (by omega) (by omega) (by omega)
      (by decide) (by decide))
  · have hodd : Odd (p^a * q^b * r^c * s^d) := by
      rw [Nat.odd_mul, Nat.odd_mul, Nat.odd_mul, Nat.odd_pow_iff ha.ne',
        Nat.odd_pow_iff hb.ne', Nat.odd_pow_iff hc.ne', Nat.odd_pow_iff hd.ne']
      exact ⟨⟨⟨hp.odd_of_ne_two (by omega), hq.odd_of_ne_two (by omega)⟩,
        hr.odd_of_ne_two (by omega)⟩, hs.odd_of_ne_two (by omega)⟩
    obtain ⟨k, hk⟩ := hodd
    rw [sigma315Factor a b c d hp hq hr hs hp0 hpq hqr hrs] at hab ⊢
    omega
  · have h640 := cap 346 346 346 346 640 hp0 (by omega) (by omega) (by omega)
      (by decide) (by decide)
    omega

end Odd315

/- Consecutive sums from the divisor layers with multipliers 1, p, q and pq. -/

namespace Odd315

theorem coreDigitLow {x : ℕ} (hl : 3 ≤ x) (hu : x ≤ 306) : Digit x := by
  unfold Digit
  omega

theorem coreDigitHigh {x : ℕ} (hl : 318 ≤ x) (hu : x ≤ 621) : Digit x := by
  unfold Digit
  omega

/-- Fill the hole between the two digit intervals by trading one or six p's for q's. -/
theorem coreTrade {d r : ℕ} (hd : 2 ≤ d) (hd' : d ≤ 102) (hr : 3 ≤ r) (hr' : r ≤ 621) :
    ∃ i z : ℕ, Digit i ∧ z ≤ 6 ∧ r = i + d * z := by
  by_cases ha : r ≤ 306
  · exact ⟨r, 0, coreDigitLow hr ha, by decide, by simp⟩
  by_cases hb : 318 ≤ r
  · exact ⟨r, 0, coreDigitHigh hb hr', by decide, by simp⟩
  by_cases hc : d ≤ 50
  · exact ⟨r - d * 6, 6, coreDigitLow (by omega) (by omega), le_rfl, by omega⟩
  · exact ⟨r - d, 1, coreDigitLow (by omega) (by omega), by decide, by omega⟩

/-- Overlapping consecutive translates of an interval cover their combined span. -/
theorem coreProgression {P : ℕ → Prop} {a n step u v x : ℕ}
    (han : a ≤ n) (hstep : u + step ≤ v + 1)
    (h : ∀ j : ℕ, a ≤ j → j ≤ n → ∀ y : ℕ, u + step*j ≤ y → y ≤ v + step*j → P y)
    (hl : u + step*a ≤ x) (hu : x ≤ v + step*n) : P x := by
  have aux : ∀ t : ℕ, a ≤ t → t ≤ n → x ≤ v + step*t → P x := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun htn hxt => h a le_rfl htn x hl hxt
    | succ t ht ih =>
      intro htn hxt
      by_cases htx : u + step*(t+1) ≤ x
      · exact h (t+1) (by omega) htn x htx hxt
      · rw [Nat.mul_succ] at htx
        exact ih (by omega) (by omega)
  exact aux n han le_rfl hu

def CoreBox (p q x : ℕ) : Prop :=
  ∃ i j k : ℕ, Digit i ∧ 3 ≤ j ∧ j ≤ 306 ∧ 3 ≤ k ∧ k ≤ 306 ∧ x = i + p*j + q*k

theorem coreAt {p q j k x : ℕ} (hp : 347 ≤ p) (hpq : p + 2 ≤ q) (hq : q ≤ 449)
    (hj : 9 ≤ j) (hj' : j ≤ 306) (hk : 3 ≤ k) (hk' : k ≤ 300)
    (hl : p*j + q*k + 3 ≤ x) (hu : x ≤ p*j + q*k + 621) : CoreBox p q x := by
  obtain ⟨d, he⟩ := Nat.exists_eq_add_of_le (show p ≤ q by omega)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show p*j + q*k ≤ x by omega)
  obtain ⟨i, z, hi, hz, heq⟩ := coreTrade (d := d) (r := r)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨u, hju⟩ := Nat.exists_eq_add_of_le (show z ≤ j by omega)
  refine ⟨i, u, k+z, hi, by omega, by omega, by omega, by omega, ?_⟩
  rw [hr, heq, he, hju]
  ring

theorem coreSpan {p q x : ℕ} (hp : 347 ≤ p) (hpq : p + 2 ≤ q) (hq : q ≤ 449)
    (hl : 5500 ≤ x) (hu : x ≤ 600*p) : CoreBox p q x := by
  refine coreProgression (a := 3) (n := 300) (step := q) (u := 3 + p*9) (v := 621 + p*306)
    (by decide) (by omega) ?_ (by omega) (by omega)
  intro k hk hk' y hly huy
  refine coreProgression (a := 9) (n := 306) (step := p) (u := 3 + q*k) (v := 621 + q*k)
    (by decide) (by omega) ?_ (by omega) (by omega)
  intro j hj hj' z hlz huz
  exact coreAt hp hpq hq hj hj' hk hk' (by omega) (by omega)

theorem coreRaise {j a : ℕ} (hj : 3 ≤ j) (hj' : j ≤ 306) (ha : a = 0 ∨ a = 315) :
    Digit (j+a) := by
  rcases ha with rfl | rfl
  · exact coreDigitLow (by omega) (by omega)
  · exact coreDigitHigh (by omega) (by omega)

/-- Two shifts by 315 extend the three-layer interval enough to skip the missing digit 2. -/
theorem coreWide {p q x : ℕ} (hp : 347 ≤ p) (hpq : p + 2 ≤ q) (hq : q ≤ 449)
    (hl : 5500 ≤ x) (hu : x ≤ 5500 + 2*(p*q)) :
    ∃ i j k : ℕ, Digit i ∧ Digit j ∧ Digit k ∧ x = i + p*j + q*k := by
  have go (a b : ℕ) (ha : a = 0 ∨ a = 315) (hb : b = 0 ∨ b = 315)
      (hxl : 5500 + p*a + q*b ≤ x) (hxu : x ≤ 600*p + p*a + q*b) :
      ∃ i j k : ℕ, Digit i ∧ Digit j ∧ Digit k ∧ x = i + p*j + q*k := by
    obtain ⟨i, j, k, hi, hj, hj', hk, hk', he⟩ :=
      coreSpan (x := x - (p*a + q*b)) hp hpq hq (by omega) (by omega)
    refine ⟨i, j+a, k+b, hi, coreRaise hj hj' ha, coreRaise hk hk' hb, ?_⟩
    rw [Nat.mul_add, Nat.mul_add]
    omega
  by_cases h : x ≤ 600*p
  · exact go 0 0 (Or.inl rfl) (Or.inl rfl) (by omega) (by omega)
  by_cases h' : x ≤ 600*p + p*315
  · exact go 315 0 (Or.inr rfl) (Or.inl rfl) (by omega) (by omega)
  have hprod := Nat.mul_le_mul_left p hq
  exact go 315 315 (Or.inr rfl) (Or.inr rfl) (by omega) (by omega)

theorem coreDigits {p q x : ℕ} (hp : 347 ≤ p) (hpq : p + 2 ≤ q) (hq : q ≤ 449)
    (hx : 5500 ≤ x) (hx' : x ≤ 100 * (p*q)) :
    ∃ i j k l : ℕ, Digit i ∧ Digit j ∧ Digit k ∧ Digit l ∧ x = i + p*j + q*k + (p*q)*l := by
  let P := fun y : ℕ =>
    ∃ i j k m : ℕ, Digit i ∧ Digit j ∧ Digit k ∧ Digit m ∧ y = i + p*j + q*k + (p*q)*m
  have go (l : ℕ) (hl : Digit l) (y : ℕ)
      (hyl : 5500 + (p*q)*l ≤ y) (hyu : y ≤ 5500 + 2*(p*q) + (p*q)*l) : P y := by
    obtain ⟨i, j, k, hi, hj, hk, he⟩ :=
      coreWide (x := y - (p*q)*l) hp hpq hq (by omega) (by omega)
    exact ⟨i, j, k, l, hi, hj, hk, hl, by omega⟩
  by_cases h : x ≤ 5500 + 2*(p*q)
  · exact go 0 (by unfold Digit; decide) x (by omega) (by omega)
  by_cases h' : x ≤ 5500 + 3*(p*q)
  · exact go 1 (by unfold Digit; decide) x (by omega) (by omega)
  refine coreProgression (P := P) (x := x) (a := 3) (n := 100) (step := p*q)
    (u := 5500) (v := 5500 + 2*(p*q))
    (by decide) (by omega) ?_ (by omega) (by omega)
  intro l hl hl'
  exact go l (coreDigitLow hl (by omega))

end Odd315

/- Small excesses are sums of allowed digits at the five weights 1, p, q, r, s. -/

namespace Odd315

private def smallCover (p q r s x : ℕ) : Prop :=
  ∃ i j k l m : ℕ, Digit i ∧ Digit j ∧ Digit k ∧ Digit l ∧ Digit m ∧
    x = i + p*j + q*k + r*l + s*m

private theorem smallAt {p q r s x i j k l m : ℕ}
    (hi : Digit i) (hj : Digit j) (hk : Digit k) (hl : Digit l) (hm : Digit m)
    (he : x = i + p*j + q*k + r*l + s*m) : smallCover p q r s x :=
  ⟨i, j, k, l, m, hi, hj, hk, hl, hm, he⟩

private theorem smallZero : Digit 0 := by unfold Digit; decide
private theorem smallOne : Digit 1 := by unfold Digit; decide
private theorem smallThree : Digit 3 := by unfold Digit; decide

private theorem smallMiss {i : ℕ} (hu : i ≤ 621) (hi : ¬ Digit i) :
    i = 2 ∨ i = 307 ∨ 310 ≤ i ∧ i ≤ 314 ∨ i = 317 := by
  unfold Digit at hi
  omega

private theorem smallOddMiss {i : ℕ} (hu : i ≤ 621) (ho : i % 2 = 1) (hi : ¬ Digit i) :
    i = 307 ∨ i = 311 ∨ i = 313 ∨ i = 317 := by
  have h := smallMiss hu hi
  omega

/-- With one exceptional tuple excluded, three single misses force p ≥ 373. The bound on
    s then gives a fourth shift. Missing all four would force three tiny prime gaps. -/
private theorem smallSingle {p q r s x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (lp : 347 ≤ p)
    (hgap : p = 349 → q = 353 → r = 359 → x ≠ 666) (hpq : p < q)
    (hqr : q < r) (hrs : r < s) (up : p ≤ 418) (uq : q ≤ 449) (ur : r ≤ 527)
    (usc : 373 ≤ p → s ≤ 660) (hx : x % 12 = 6) (hl : 625 ≤ x) (hu : x < p+q) :
    smallCover p q r s x := by
  by_cases h1 : Digit (x-p)
  · exact smallAt h1 smallOne smallZero smallZero smallZero (by omega)
  by_cases h2 : Digit (x-q)
  · exact smallAt h2 smallZero smallOne smallZero smallZero (by omega)
  by_cases h3 : Digit (x-r)
  · exact smallAt h3 smallZero smallZero smallOne smallZero (by omega)
  have po := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have qo := hq.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have ro := hr.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have so := hs.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have a := smallOddMiss (by omega) (by omega) h1
  have b := smallOddMiss (by omega) (by omega) h2
  have c := smallOddMiss (by omega) (by omega) h3
  have a' : x-p = 313 ∨ x-p = 317 := by omega
  have hp361 : p ≠ 361 := fun h =>
    Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 361) (by decide) (by decide) (h ▸ hp)
  have hp365 : p ≠ 365 := fun h =>
    Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 365) (by decide) (by decide) (h ▸ hp)
  have hq355 : q ≠ 355 := fun h =>
    Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 355) (by decide) (by decide) (h ▸ hq)
  have hr355 : r ≠ 355 := fun h =>
    Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 355) (by decide) (by decide) (h ▸ hr)
  have low : 373 ≤ p := by
    by_contra hlt
    exact hgap (by omega) (by omega) (by omega) (by omega)
  have us := usc low
  by_cases h4 : Digit (x-s)
  · exact smallAt h4 smallZero smallZero smallZero smallOne (by omega)
  have d := smallOddMiss (by omega) (by omega) h4
  have gaps : x = p+317 ∧ x = q+313 ∧ x = r+311 := by omega
  have hq377 : q ≠ 377 := fun h =>
    Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 377) (by decide) (by decide) (h ▸ hq)
  have hp385 : p ≠ 385 := fun h =>
    Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 385) (by decide) (by decide) (h ▸ hp)
  have hr403 : r ≠ 403 := fun h =>
    Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 403) (by decide) (by decide) (h ▸ hr)
  have hq413 : q ≠ 413 := fun h =>
    Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 413) (by decide) (by decide) (h ▸ hq)
  omega

private theorem smallEvenMiss {i : ℕ} (hl : 3 ≤ i) (hu : i ≤ 621) (he : i % 2 = 0)
    (hi : ¬ Digit i) : 310 ≤ i ∧ i ≤ 314 := by
  have h := smallMiss hu hi
  omega

private theorem smallAvoidThree {p : ℕ} (hp : p.Prime) (hl : 3 < p) : p % 3 ≠ 0 :=
  fun h => Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h) (by decide) hl hp

/-- The three pair shifts miss only if p, q, r are consecutive odd numbers.
    One would then be divisible by three. -/
private theorem smallPair {p q r s x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (lp : 347 ≤ p) (hpq : p < q) (hqr : q < r)
    (up : p ≤ 418) (ur : r ≤ 527) (hx : x % 12 = 6)
    (hl : p+q ≤ x) (hu : x < p*3) : smallCover p q r s x := by
  by_cases h1 : Digit (x-(p+q))
  · exact smallAt h1 smallOne smallOne smallZero smallZero (by omega)
  by_cases ht : x-(p+q) = 2
  · have h : Digit (p+2) := by unfold Digit; omega
    exact smallAt h smallZero smallOne smallZero smallZero (by omega)
  have po := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have qo := hq.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have ro := hr.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have a := smallMiss (by omega) h1
  have a' := smallEvenMiss (by omega) (by omega) (by omega) h1
  by_cases h2 : Digit (x-(p+r))
  · exact smallAt h2 smallOne smallZero smallOne smallZero (by omega)
  by_cases h3 : Digit (x-(q+r))
  · exact smallAt h3 smallZero smallOne smallOne smallZero (by omega)
  have b := smallEvenMiss (by omega) (by omega) (by omega) h2
  have c := smallEvenMiss (by omega) (by omega) (by omega) h3
  have gaps : q = p+2 ∧ r = p+4 := by omega
  have p3 := smallAvoidThree hp (by omega)
  have q3 := smallAvoidThree hq (by omega)
  have r3 := smallAvoidThree hr (by omega)
  rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h <;> omega

/-- With three factors, use 3p, p+q+r or 3r. If the first two shifts miss
    then r-p is at most eight, so the last shift lands in the low digit interval. -/
private theorem smallTriple {p q r s x : ℕ} (lp : 347 ≤ p) (hpq : p+2 ≤ q)
    (hqr : q+2 ≤ r) (up : p ≤ 418) (uq : q ≤ 449) (ur : r ≤ 527)
    (po : p % 2 = 1) (hx : x % 12 = 6) (hl : p*3 ≤ x) (hu : x < p*4) :
    smallCover p q r s x := by
  by_cases h1 : Digit (x-p*3)
  · exact smallAt h1 smallThree smallZero smallZero smallZero (by omega)
  have a := smallMiss (by omega) h1
  have a' : 307 ≤ x-p*3 ∧ x-p*3 ≤ 317 := by omega
  by_cases h2 : Digit (x-(p+q+r))
  · exact smallAt h2 smallOne smallOne smallOne smallZero (by omega)
  have b := smallMiss (by omega) h2
  have rb : r ≤ p + 8 := by omega
  have h3 : Digit (x-r*3) := by unfold Digit; omega
  exact smallAt h3 smallZero smallZero smallThree smallZero (by omega)

/-- For a quotient t from four to fifteen, try t copies of p. If the remainder is
    two, return one copy to it. For middle gaps, try swapping one or all p's to q. -/
private theorem smallMany {p q r s x : ℕ} (lp : 347 ≤ p) (up : p ≤ 418)
    (hpq : p+2 ≤ q) (uq : q ≤ 449) (hl : p*4 ≤ x) (hu : x ≤ 5500) :
    smallCover p q r s x := by
  let t := x / p
  let i := x % p
  have eq : i + p*t = x := Nat.mod_add_div x p
  have lt : i < p := Nat.mod_lt x (by omega)
  have tl : 4 ≤ t := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by omega)
  have tu : t ≤ 15 := by
    have ht := Nat.mul_le_mul_right t lp
    omega
  have ta : Digit t := by unfold Digit; omega
  have tb : Digit (t-1) := by unfold Digit; omega
  have pt : p*(t-1) + p = p*t := by
    rw [← Nat.mul_succ, show (t-1).succ = t by omega]
  by_cases h1 : Digit i
  · exact smallAt h1 ta smallZero smallZero smallZero (by omega)
  by_cases ht : i = 2
  · have h : Digit (p+2) := by unfold Digit; omega
    exact smallAt h tb smallZero smallZero smallZero (by omega)
  have a := smallMiss (by omega) h1
  let d := q-p
  have qeq : q = p+d := by unfold d; omega
  by_cases h2 : Digit (i-d)
  · exact smallAt h2 tb smallOne smallZero smallZero (by omega)
  have b := smallMiss (by omega) h2
  have ud : d ≤ 10 := by omega
  have udt := Nat.mul_le_mul ud tu
  have ldt := Nat.mul_le_mul_left d tl
  have h3 : Digit (i-d*t) := by unfold Digit; omega
  have qt : q*t = p*t + d*t := by rw [qeq, Nat.add_mul]
  exact smallAt h3 smallZero ta smallZero smallZero (by omega)

theorem smallDigits {p q r s x : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (lp : 347 ≤ p)
    (hgap : p = 349 → q = 353 → r = 359 → x ≠ 666) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (up : p ≤ 418) (uq : q ≤ 449) (ur : r ≤ 527) (_us : s ≤ 1097)
    (usc : 373 ≤ p → s ≤ 660) (hx : x % 12 = 6) (hx' : x ≤ 5500) :
    ∃ i j k l m : ℕ, Digit i ∧ Digit j ∧ Digit k ∧ Digit l ∧ Digit m ∧
      x = i + p*j + q*k + r*l + s*m := by
  by_cases h0 : x ≤ 624
  · have h : Digit x := by unfold Digit; omega
    exact smallAt h smallZero smallZero smallZero smallZero (by omega)
  by_cases h1 : x < p+q
  · exact smallSingle hp hq hr hs lp hgap hpq hqr hrs up uq ur usc hx (by omega) h1
  by_cases h2 : x < p*3
  · exact smallPair hp hq hr lp hpq hqr up ur hx (by omega) h2
  have po := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have qo := hq.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have ro := hr.mod_two_eq_one_iff_ne_two.mpr (by omega)
  by_cases h3 : x < p*4
  · exact smallTriple lp (by omega) (by omega) up uq ur po hx (by omega) h3
  exact smallMany lp up (by omega) uq (by omega) hx'

end Odd315

/- A consecutive interval of divisor sums can be extended by a prime power. -/

namespace Odd315

open Finset

/-- Small representatives of all residue classes, using divisors of the coprime part. -/
def Reserve (t u : ℕ) : Prop :=
  ∀ x : ℕ, 10000 ≤ x → ∃ d : ℕ, d ≤ 10000 ∧ Reach u d ∧ d ≡ x [MOD t]

/-- The nine choices 3 through 11 give distinct residues, only eight of which could be holes. -/
lemma reserve_two {t v : ℕ} (ht : 347 ≤ t) (ht' : t ≤ 449)
    (hv : 347 ≤ v) (hv' : v ≤ 449) (hcop : Nat.Coprime t v) :
    Reserve t (v * 315) := by
  intro x hx
  let f : ℕ → ℕ := fun j => (x - v*j) % t
  have hsize {j : ℕ} (hj : j ∈ Icc 3 11) : v*j ≤ 4939 :=
    Nat.mul_le_mul hv' (mem_Icc.mp hj).2
  have heq {j : ℕ} (hj : j ∈ Icc 3 11) : f j + v*j ≡ x [MOD t] := by
    have h : f j ≡ x - v*j [MOD t] := Nat.mod_mod _ _
    have hle : v*j ≤ x := by have := hsize hj; omega
    simpa only [Nat.sub_add_cancel hle] using h.add_right (v*j)
  have hit : ∃ j ∈ Icc 3 11, Digit (f j) := by
    by_contra! hbad
    let holes : Finset ℕ := {2, 307, 310, 311, 312, 313, 314, 317}
    have hm : Set.MapsTo f ↑(Icc 3 11) ↑holes := by
      intro j hj
      have hl : f j < t := Nat.mod_lt _ (by omega)
      have hh := hbad j hj
      unfold Digit at hh
      change f j ∈ holes
      simp only [holes, mem_insert, mem_singleton]
      omega
    obtain ⟨j, hj, k, hk, hne, hfk⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to (by decide : holes.card < (Icc 3 11).card) hm
    have hm' : v*j ≡ v*k [MOD t] := Nat.ModEq.add_left_cancel
      (show f j ≡ f k [MOD t] from hfk ▸ Nat.ModEq.refl _) ((heq hj).trans (heq hk).symm)
    exact hne ((Nat.ModEq.cancel_left_of_coprime hcop hm').eq_of_lt_of_lt
      (by have := (mem_Icc.mp hj).2; omega) (by have := (mem_Icc.mp hk).2; omega))
  obtain ⟨j, hj, hfj⟩ := hit
  have hd : Digit j := by obtain ⟨_,_⟩ := mem_Icc.mp hj; unfold Digit; omega
  exact ⟨f j + v*j, by have := hsize hj; have := hfj.1; omega,
    two_digits (by omega) hfj hd, heq hj⟩

/-- The upper endpoint is deliberately generous compared with the excess bound. -/
def Wide (m : ℕ) : Prop := ∀ x : ℕ, 5500 ≤ x → x ≤ 100*m → Reach (315*m) x

lemma Wide.reserve {m t : ℕ} (hw : Wide m) (hm : 120409 ≤ m) (ht : 0 < t) (ht' : t ≤ 1097) :
    Reserve t (315*m) := by
  intro x hx
  let y := (x - 5500) % t
  have hy : y < t := Nat.mod_lt _ ht
  have he : y ≡ x - 5500 [MOD t] := Nat.mod_mod _ _
  refine ⟨5500+y, by omega, hw _ (by omega) (by omega), ?_⟩
  simpa only [Nat.add_sub_of_le (show 5500 ≤ x by omega)] using he.add_left 5500

lemma Wide.grow {m u t : ℕ} (hw : Wide m) (hm : 120409 ≤ m)
    (ht : 0 < t) (ht' : t ≤ 1097) (hu : u ∣ 315*m) (hfree : ¬ t ∣ u)
    (hr : Reserve t u) : Wide (m*t) := by
  intro x hlo hhi
  by_cases hsmall : x ≤ 100*m
  · rw [← mul_assoc]
    exact (hw _ hlo hsmall).of_dvd (dvd_mul_right _ _) (by positivity)
  obtain ⟨d, hd, hrd, he⟩ := hr x (by omega)
  obtain ⟨y, hy⟩ := (Nat.modEq_iff_dvd' (by omega : d ≤ x)).mp he
  have hxy : x = d + t*y := by omega
  have hly : 5500 ≤ y := by
    apply Nat.le_of_mul_le_mul_left _ ht
    rw [Nat.mul_comm t 5500]
    omega
  have huy : y ≤ 100*m := by
    apply Nat.le_of_mul_le_mul_left _ ht
    rw [Nat.mul_comm t (100*m), mul_assoc]
    omega
  rw [show 315*(m*t) = t*(315*m) by ac_rfl, hxy]
  exact splice ht (by positivity) hfree hu hrd (hw _ hly huy)

lemma Wide.grow_pow {m u t : ℕ} (hw : Wide m) (hm : 120409 ≤ m)
    (ht : 0 < t) (ht' : t ≤ 1097) (hu : u ∣ 315*m) (hfree : ¬ t ∣ u)
    (hr : Reserve t u) (e : ℕ) : Wide (m*t^e) := by
  induction e with
  | zero => simpa
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    have hm' : m ≤ m*t^e := Nat.le_mul_of_pos_right _ (by positivity)
    refine ih.grow (hm.trans hm') ht ht' ?_ hfree hr
    rw [← mul_assoc]
    exact hu.trans (dvd_mul_right _ _)

end Odd315

/- Use the two smallest prime factors above 315 to start the interval. -/

namespace Odd315

lemma base_coprime {p : ℕ} (hp : p.Prime) (hp0 : 315 < p) : p.Coprime 315 :=
  Nat.coprime_of_lt_prime (by decide) hp0 hp

lemma pair_coprime {p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (ht : t.Prime)
    (hp0 : 347 ≤ p) (hpq : p < q) (hqt : q < t) : t.Coprime (315*(p*q)) :=
  (base_coprime ht (by omega)).mul_right
    (((Nat.coprime_primes ht hp).mpr (by omega)).mul_right
      ((Nat.coprime_primes ht hq).mpr hqt.ne'))

lemma core_wide {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp0 : 347 ≤ p)
    (hpq : p < q) (uq : q ≤ 449) : Wide (p*q) := by
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hqo := hq.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hnd : ¬ q ∣ p*315 := hq.coprime_iff_not_dvd.mp
    (((Nat.coprime_primes hq hp).mpr hpq.ne').mul_right (base_coprime hq (by omega)))
  intro x hlow hhigh
  obtain ⟨i, j, k, l, hi, hj, hk, hl, rfl⟩ :=
    coreDigits hp0 (by omega) uq hlow hhigh
  rw [show 315*(p*q) = q*(p*315) by ac_rfl,
    show i + p*j + q*k + p*q*l = i + p*j + q*(k+p*l) by ring]
  exact splice hq.pos (by positivity) hnd dvd_rfl
    (two_digits (by omega) hi hj) (two_digits (by omega) hk hl)

/-- First raise the exponents of p and q, then include r and s.
The digit representatives for each step avoid the prime being adjoined. -/
theorem all_wide {p q r s a b : ℕ} (c d : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp0 : 347 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (uq : q ≤ 449) (us : s ≤ 1097) :
    Wide (p^a * q^b * r^c * s^d) := by
  have hi : 120409 ≤ p*q := Nat.mul_le_mul hp0 (le_trans hp0 hpq.le)
  have grow {m t u : ℕ} (H : p*q ≤ m ∧ p*q ∣ m ∧ Wide m) (e : ℕ)
      (ht : t.Prime) (ht' : t ≤ 1097) (hu : u ∣ 315*(p*q))
      (hfree : Nat.Coprime t u) (hrsv : Reserve t u) :
      p*q ≤ m*t^e ∧ p*q ∣ m*t^e ∧ Wide (m*t^e) := by
    refine ⟨H.1.trans (Nat.le_mul_of_pos_right _ (pow_pos ht.pos e)),
      H.2.1.trans (dvd_mul_right _ _), ?_⟩
    exact H.2.2.grow_pow (hi.trans H.1) ht.pos ht'
      (hu.trans (Nat.mul_dvd_mul dvd_rfl H.2.1)) (ht.coprime_iff_not_dvd.mp hfree) hrsv e
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have base := core_wide hp hq hp0 hpq uq
  have hpq' := (Nat.coprime_primes hp hq).mpr hpq.ne
  have H₁ := grow (m := p*q) ⟨le_rfl, dvd_rfl, base⟩ a hp (by omega)
    (u := q*315) (by exact ⟨p, by ac_rfl⟩) (hpq'.mul_right (base_coprime hp (by omega)))
    (reserve_two hp0 (by omega) (by omega) uq hpq')
  have H₂ := grow H₁ b hq (by omega) (u := p*315) (by exact ⟨q, by ac_rfl⟩)
    (hpq'.symm.mul_right (base_coprime hq (by omega)))
    (reserve_two (by omega) uq hp0 (by omega) hpq'.symm)
  have H₃ := grow H₂ c hr (by omega) dvd_rfl (pair_coprime hp hq hr hp0 hpq hqr)
    (base.reserve hi hr.pos (by omega))
  have H₄ := grow H₃ d hs us dvd_rfl (pair_coprime hp hq hs hp0 hpq (hqr.trans hrs))
    (base.reserve hi hs.pos us)
  rw [pow_succ, pow_succ, show p^a*p*(q^b*q) = p*q*p^a*q^b by ac_rfl]
  exact H₄.2.2

end Odd315

/- Represent the required excess by distinct proper divisors and take the complement. -/

namespace Odd315

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma add_single {v t y j : ℕ} (ht : t.Prime) (hv : 0 < v)
    (hc : t.Coprime v) (hdiv : 315 ∣ v) (hy : Reach v y) (hj : Digit j) :
    Reach (t*v) (y + t*j) :=
  splice ht.pos hv (ht.coprime_iff_not_dvd.mp hc) dvd_rfl hy
    ((digit_reach hj).of_dvd hdiv hv.ne')

lemma small_reach {p q r s a b c d i j k l m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp0 : 347 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hi : Digit i) (hj : Digit j) (hk : Digit k) (hl : Digit l) (hm : Digit m) :
    Reach (315 * (p^a * q^b * r^c * s^d)) (i + p*j + q*k + r*l + s*m) := by
  have ⟨hp1,hq1,hr1,hs1⟩ : 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < s := ⟨hp.pos,hq.pos,hr.pos,hs.pos⟩
  have hqp := ((Nat.coprime_primes hq hp).mpr hpq.ne').mul_right (base_coprime hq (by omega))
  have hQ := add_single hq (by positivity) hqp (dvd_mul_left _ _)
    (two_digits (by omega) hi hj) hk
  have hrc := pair_coprime hp hq hr hp0 hpq hqr
  have hsc := pair_coprime hp hq hs hp0 hpq (hqr.trans hrs)
  rw [show q*(p*315) = 315*(p*q) by ac_rfl] at hQ
  have hR := add_single hr (by positivity) hrc (dvd_mul_right _ _) hQ hl
  have hS := add_single hs (by positivity)
    (((Nat.coprime_primes hs hr).mpr hrs.ne').mul_right hsc)
    ((dvd_mul_right _ _).trans (dvd_mul_left _ _)) hR hm
  rw [show s*(r*(315*(p*q))) = 315*(p*q*r*s) by ac_rfl] at hS
  exact hS.of_dvd (Nat.mul_dvd_mul dvd_rfl (Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (dvd_pow_self p ha.ne') (dvd_pow_self q hb.ne'))
    (dvd_pow_self r hc.ne')) (dvd_pow_self s hd.ne'))) (by positivity)

lemma of_excess {n : ℕ} (ha : n.Abundant) (hsmall : σ 1 n - 2*n < n)
    (hex : Reach n (σ 1 n - 2*n)) : n.Pseudoperfect := by
  obtain ⟨A, hA, hsum⟩ := hex
  have hsub : A ⊆ n.properDivisors := by
    intro z hz
    have hz' : z ≤ ∑ i ∈ A, i := single_le_sum (f := fun i : ℕ => i) (by intros; omega) hz
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors (hA hz), by omega⟩
  refine ⟨by omega, n.properDivisors \ A, sdiff_subset, ?_⟩
  have heq := sum_sdiff (f := fun i : ℕ => i) hsub
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  unfold Nat.Abundant at ha
  omega

/-- The digit argument has just one exceptional small excess for p ≥ 347. -/
theorem excludeUnless {p q r s a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp0 : 347 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hgap : p = 349 → q = 353 → r = 359 →
      σ 1 (315 * (p^a * q^b * r^c * s^d)) - 2 * (315 * (p^a * q^b * r^c * s^d)) ≠ 666) :
    ¬ (315 * (p^a * q^b * r^c * s^d)).Weird := by
  rintro ⟨hab, hnot⟩
  obtain ⟨up, uq, ur, us, usc, he, hbound⟩ :=
    primeBounds hp hq hr hs hp0 hpq hqr hrs ha hb hc hd hab
  have hv : 0 < p^a * q^b * r^c * s^d :=
    mul_pos (mul_pos (mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)) (pow_pos hr.pos c))
      (pow_pos hs.pos d)
  apply hnot
  refine of_excess hab (by omega) ?_
  rcases le_total (σ 1 (315 * (p^a * q^b * r^c * s^d)) -
    2 * (315 * (p^a * q^b * r^c * s^d))) 5500 with hlow | hhigh
  · obtain ⟨i,j,k,l,m,hi,hj,hk,hl,hm,hx⟩ :=
      smallDigits hp hq hr hs hp0 hgap hpq hqr hrs up uq ur us usc he hlow
    rw [hx]
    exact small_reach hp hq hr hs hp0 hpq hqr hrs ha hb hc hd hi hj hk hl hm
  · exact all_wide c d hp hq hr hs hp0 hpq hqr hrs ha hb uq us _ hhigh (by omega)

/-- Both registered cases follow without imposing the size cutoff or primitive abundance. -/
theorem exclude {p q r s a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hcase : p = 347 ∨ 355 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ¬ (315 * (p^a * q^b * r^c * s^d)).Weird := by
  exact excludeUnless hp hq hr hs (by omega) hpq hqr hrs ha hb hc hd (by omega)

end Odd315

/-
# The exceptional excess 666

The only gap in the small-sum argument for p ≥ 347 uses 349, 353, 359.
The divisor sum would then force the fourth prime to be either 924 or 931.
-/

namespace Odd315

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private lemma tail_bound {p : ℕ} (hp : p.Prime) (i a : ℕ) :
    σ 1 (p^i) * p^a ≤ σ 1 (p^(i+a)) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
  induction i with
  | zero =>
    rw [zero_add, sum_range_one, pow_zero, one_mul]
    exact single_le_sum (f := fun j => p^j) (by intros; omega) (by simp)
  | succ i ih =>
    rw [sum_range_succ, Nat.add_mul, Nat.succ_add, sum_range_succ _ (i+a+1),
      ← pow_add p (i+1) a, show i+1+a = i+a+1 by omega]
    exact Nat.add_le_add_right ih _

private lemma regroup (f u v w x a b c d : ℕ) :
    f * (u*v*w*x) * (a*b*c*d) = f * ((u*a)*(v*b)*(w*c)*(x*d)) := by
  ac_rfl

private lemma low_bound {s i w : ℕ} (hs : s.Prime)
    (h349 : Nat.Prime 349) (h353 : Nat.Prime 353) (h359 : Nat.Prime 359) (a b c d : ℕ)
    (hw : w ≤ σ 1 (353^i))
    (hcalc : 630 * (349^2 * 353^i * 359^2 * s) + 667 ≤
      624 * (122151 * w * 129241 * (s+1))) :
    630 * (349^(2+a) * 353^(i+b) * 359^(2+c) * s^(1+d)) + 667 ≤
    624 * (σ 1 (349^(2+a)) * σ 1 (353^(i+b)) * σ 1 (359^(2+c)) * σ 1 (s^(1+d))) := by
  have h1 : 122151 = σ 1 (349^2) := by rw [sigma_one_apply_prime_pow h349]; decide
  have h2 : 129241 = σ 1 (359^2) := by rw [sigma_one_apply_prime_pow h359]; decide
  have h3 : s+1 = σ 1 (s^1) := by
    rw [sigma_one_apply_prime_pow hs, sum_range_succ, sum_range_one, pow_zero, pow_one, add_comm]
  let v := 349^a * 353^b * 359^c * s^d
  have hv : 1 ≤ v :=
    mul_pos (mul_pos (mul_pos (pow_pos h349.pos a) (pow_pos h353.pos b))
      (pow_pos h359.pos c)) (pow_pos hs.pos d)
  calc
    _ ≤ 630 * (349^(2+a) * 353^(i+b) * 359^(2+c) * s^(1+d)) + 667*v :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hv) _
    _ = (630 * (349^2 * 353^i * 359^2 * s) + 667) * v := by
      unfold v
      rw [pow_add, pow_add, pow_add, pow_add, pow_one, Nat.add_mul]
      rw [regroup]
    _ ≤ _ := Nat.mul_le_mul_right v hcalc
    _ = 624 * ((σ 1 (349^2) * 349^a) * (w * 353^b) *
          (σ 1 (359^2) * 359^c) * (σ 1 (s^1) * s^d)) := by
      unfold v
      rw [h1, h2, h3, regroup]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (tail_bound h349 2 a)
        ((Nat.mul_le_mul_right _ hw).trans (tail_bound h353 i b)))
      (tail_bound h359 2 c)) (tail_bound hs 1 d))

/-- The excess 666 is prime to 5. Thus the powers of 349 and 359 both have
exponent at least two. Lower and upper estimates then leave only composite s. -/
theorem gap666 {s a b c d : ℕ} (hp : Nat.Prime 349) (hq : Nat.Prime 353)
    (hr : Nat.Prime 359) (hs : s.Prime) (hrs : 359 < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    σ 1 (315 * (349^a * 353^b * 359^c * s^d)) - 2 * (315 * (349^a * 353^b * 359^c * s^d)) ≠ 666 := by
  intro he
  have hf := sigma315Factor a b c d hp hq hr hs (by decide) (by decide) (by decide) hrs
  have eq : 624 * (σ 1 (349^a) * σ 1 (353^b) * σ 1 (359^c) * σ 1 (s^d)) =
      630 * (349^a * 353^b * 359^c * s^d) + 666 := by omega
  have ha' : 2 ≤ a := by
    by_contra hn
    have hv : σ 1 (349^a) = 350 := by
      rw [show a = 1 by omega, sigma_one_apply_prime_pow hp]
      decide
    rw [hv, Nat.mul_assoc 350, Nat.mul_assoc 350, ← Nat.mul_assoc 624] at eq
    omega
  have hc' : 2 ≤ c := by
    by_contra hn
    have hv : σ 1 (359^c) = 360 := by
      rw [show c = 1 by omega, sigma_one_apply_prime_pow hr]
      decide
    rw [hv, mul_comm _ 360, Nat.mul_assoc 360, ← Nat.mul_assoc 624] at eq
    omega
  have cap := sigma315Cap a b c d hp hq hr hs (by decide) (by decide) (by decide) hrs
  have high : 630 * (349^a * 353^b * 359^c * s^d) <
      σ 1 (315 * (349^a * 353^b * 359^c * s^d)) := by omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc'
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hd
  by_cases h : b = 1
  · have hu : s ≤ 924 := by
      by_contra hn
      exact high.not_ge (cap 348 353 358 924 630 (by decide) (.inr ⟨rfl,h⟩) (by decide)
        (by omega) (by decide) (by decide))
    have hl : 924 ≤ s := by
      by_contra hn
      have ht := low_bound (i := 1) (w := 354) hs hp hq hr i 0 k l
        (by rw [sigma_one_apply_prime_pow hq]; decide) (by norm_num; omega)
      subst b
      exact Nat.not_succ_le_self _ (ht.trans_eq eq)
    exact Nat.not_prime_of_dvd_of_lt (by decide : 2 ∣ 924) (by decide) (by decide)
      ((show s = 924 by omega) ▸ hs)
  · have hu : s ≤ 931 := by
      by_contra hn
      exact high.not_ge (cap 348 352 358 931 630 (by decide) (.inl (by decide)) (by decide)
        (by omega) (by decide) (by decide))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ b)
    have hl : 931 ≤ s := by
      by_contra hn
      have ht := low_bound (i := 2) (w := 124963) hs hp hq hr i j k l
        (by rw [sigma_one_apply_prime_pow hq]; decide) (by norm_num; omega)
      exact Nat.not_succ_le_self _ (ht.trans_eq eq)
    exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 931) (by decide) (by decide)
      ((show s = 931 by omega) ▸ hs)

/-- All four-prime-power products with the first prime at least 347. -/
theorem excludeAll {p q r s a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp0 : 347 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ¬ (315 * (p^a * q^b * r^c * s^d)).Weird := by
  refine excludeUnless hp hq hr hs hp0 hpq hqr hrs ha hb hc hd ?_
  rintro rfl rfl rfl
  exact gap666 hp hq hr hs hrs ha hb hc hd

end Odd315

/- H1 starts the four variable prime powers at 319. The smaller slots
331 and 337 are supplied by its premise. The interval argument handles the rest. -/

set_option maxRecDepth 4000 in
private lemma first_slot {p : ℕ} (hp : p.Prime) (hp0 : 319 ≤ p) :
    p = 331 ∨ p = 337 ∨ 347 ≤ p := by
  by_cases h : 347 ≤ p
  · exact .inr (.inr h)
  have check : ∀ i : Fin 28, Nat.Prime (319 + i.val) →
      319 + i.val = 331 ∨ 319 + i.val = 337 := by decide +kernel
  have he : 319 + (p - 319) = p := Nat.add_sub_of_le hp0
  have hh := check ⟨p - 319, by omega⟩
  dsimp only at hh
  rw [he] at hh
  exact (hh hp).imp_right Or.inl

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨h331, h337, _⟩ xs ys ⟨hx, hy, hlen⟩ hpair n hlt hw hdef
  obtain ⟨z3, xs₁, h3, hx1, rfl⟩ := List.forall₂_cons_left_iff.mp hx
  obtain ⟨z5, xs₂, h5, hx2, rfl⟩ := List.forall₂_cons_left_iff.mp hx1
  obtain ⟨z7, tail, h7, hx3, rfl⟩ := List.forall₂_cons_left_iff.mp hx2
  have ez3 : z3 = (3,2) := Prod.ext h3.2.1.symm (h3.2.2.2 rfl).symm
  have ez5 : z5 = (5,1) := Prod.ext h5.2.1.symm (h5.2.2.2 rfl).symm
  have ez7 : z7 = (7,1) := Prod.ext h7.2.1.symm (h7.2.2.2 rfl).symm
  have ht := List.forall₂_nil_left_iff.mp hx3
  subst z3 z5 z7 tail
  obtain ⟨⟨p,a⟩,⟨q,b⟩,⟨r,c⟩,⟨s,d⟩,rfl⟩ := List.length_eq_four.mp hlen
  dsimp only [List.foldr] at hy
  obtain ⟨hp0,_,hp,_,ha,hpq,hq2,hq,hqo,hb,hqr,hr2,hr,hro,hc,hrs,hs2,hs,hso,hd,_⟩ := hy
  rcases first_slot hp hp0 with rfl | rfl | hp0'
  · refine h331 [(3,2),(5,1),(7,1),(331,a)] [(q,b),(r,c),(s,d)]
      ⟨?_, ?_, rfl⟩ hpair hlt hw hdef
    · exact .cons h3 (.cons h5 (.cons h7 (.cons ⟨hp, rfl, ha, by simp⟩ .nil)))
    · exact ⟨hpq, hq2, hq, hqo, hb, hqr, hr2, hr, hro, hc, hrs, hs2, hs, hso, hd, trivial⟩
  · refine h337 [(3,2),(5,1),(7,1),(337,a)] [(q,b),(r,c),(s,d)]
      ⟨?_, ?_, rfl⟩ hpair hlt hw hdef
    · exact .cons h3 (.cons h5 (.cons h7 (.cons ⟨hp, rfl, ha, by simp⟩ .nil)))
    · exact ⟨hpq, hq2, hq, hqo, hb, hqr, hr2, hr, hro, hc, hrs, hs2, hs, hso, hd, trivial⟩
  apply Odd315.excludeAll hp hq hr hs hp0' (by omega) (by omega) (by omega) ha hb hc hd
  change Nat.Weird (3^2 * (5^1 * (7^1 * (p^a * (q^b * (r^c * (s^d * 1))))))) at hw
  convert hw using 1
  ring
