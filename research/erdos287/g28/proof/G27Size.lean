import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Gap287.G27

open Finset

/-!
A short row is a row of multiples of a prime power q with
M < (2^20 + 1) * q.  We bound the reciprocal mass of any union of
such rows.  For small prime bases we keep the first eligible power
only.  For large primes we sum a primorial estimate over dyadic bands.
A row with base q contributes at most 21/q. The sum over bases is at
most 1/1000 + 21/2000, and the prime-counting term is at most 4/1000.
One additional row of multiples of any q > B contributes at most 3/1000.
-/

private def rowMass (T : Finset ℕ) : ℚ :=
  ∑ n ∈ T, 1 / (n : ℚ)

private lemma rowMass_nonneg (T : Finset ℕ) : 0 ≤ rowMass T :=
  sum_nonneg fun _ _ ↦ by positivity

private lemma rowMass_union (T U : Finset ℕ) :
    rowMass (T ∪ U) ≤ rowMass T + rowMass U := by
  have h : rowMass (T ∪ U) + rowMass (T ∩ U) = rowMass T + rowMass U :=
    sum_union_inter
  exact (le_add_of_nonneg_right (rowMass_nonneg _)).trans_eq h

/-- Each term costs at most K/M. -/
private lemma rowMass_bound {T : Finset ℕ} {M K r : ℕ} (hM : 0 < M) (hr : 0 < r)
    (large : ∀ q ∈ T, M < K * q) (size : r * K * T.card ≤ M) :
    rowMass T ≤ 1 / (r : ℚ) := by
  calc
    rowMass T ≤ ∑ _q ∈ T, (K : ℚ) / M := by
      refine sum_le_sum fun q hq ↦ ?_
      have h := large q hq
      have hpos : 0 < q := Nat.pos_of_ne_zero fun hz ↦ by simp [hz] at h
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast h.le
    _ = ((T.card : ℚ) * K) / M := by rw [sum_const, nsmul_eq_mul, mul_div_assoc]
    _ ≤ 1 / (r : ℚ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        mul_comm _ (r : ℚ), mul_comm (T.card : ℚ), ← mul_assoc]
      exact_mod_cast size

/-- The product of these distinct primes is squeezed between
2^(8000 * card) and the primorial, which is at most 2^(2 * X). -/
private lemma largePrimeCard {T : Finset ℕ} {X : ℕ}
    (h : ∀ p ∈ T, p.Prime ∧ 2 ^ 8000 ≤ p ∧ p ≤ X) :
    4000 * T.card ≤ X := by
  have sub : T ⊆ Nat.primesLE X :=
    fun p hp ↦ Nat.mem_primesLE.mpr ⟨(h p hp).2.2, (h p hp).1⟩
  have bound : (2 : ℕ) ^ (8000 * T.card) ≤ 2 ^ (2 * X) := by
    calc
      (2 : ℕ) ^ (8000 * T.card) = ∏ _p ∈ T, (2 : ℕ) ^ 8000 := by
        rw [pow_mul, prod_const]
      _ ≤ ∏ p ∈ T, p :=
        prod_le_prod (fun _ _ ↦ Nat.zero_le _) (fun p hp ↦ (h p hp).2.1)
      _ ≤ ∏ p ∈ Nat.primesLE X, p :=
        prod_le_prod_of_subset_of_one_le sub (fun _ _ ↦ Nat.zero_le _)
          (fun _ hp _ ↦ (Nat.prime_of_mem_primesLE hp).one_le)
      _ = primorial X := (primorial_eq_prod_primesLE _).symm
      _ ≤ 4 ^ X := primorial_le_four_pow X
      _ = 2 ^ (2 * X) := by rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
  have e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound
  omega

private lemma primeScale {i j B : ℕ} (hij : 11 + i ≤ j) (b : 2 ^ j ≤ B) :
    2000 * 2 ^ i ≤ B := calc
  2000 * 2 ^ i ≤ 2 ^ 11 * 2 ^ i :=
    Nat.mul_le_mul_right _ (by decide : (2000 : ℕ) ≤ 2 ^ 11)
  _ = 2 ^ (11 + i) := (pow_add (2 : ℕ) 11 i).symm
  _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hij
  _ ≤ B := b

/-- A deliberately loose count at the square root of the maximum. -/
private lemma smallPrimeCount {B : ℕ} (b : 2 ^ 8500 ≤ B) :
    1000 * Nat.primeCounting B ≤ B := by
  let T := Nat.primesLE B
  have small : (T.filter (fun p ↦ p < 2 ^ 8000)).card ≤ 2 ^ 8000 := by
    have s : T.filter (fun p ↦ p < 2 ^ 8000) ⊆ range (2 ^ 8000) :=
      fun _ hp ↦ mem_range.mpr (mem_filter.mp hp).2
    exact (card_le_card s).trans_eq (card_range _)
  have large : 4000 * (T.filter (fun p ↦ ¬ p < 2 ^ 8000)).card ≤ B := by
    refine largePrimeCard fun p hp ↦ ?_
    obtain ⟨ht, hl⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primesLE ht, le_of_not_gt hl, Nat.le_of_mem_primesLE ht⟩
  have scale := primeScale (i := 8000) (by decide : 11 + 8000 ≤ 8500) b
  have split := card_filter_add_card_filter_not (s := T) (fun p ↦ p < 2 ^ 8000)
  have total : T.card = Nat.primeCounting B := Nat.primesLE_card_eq_primeCounting B
  omega

/-- The top dyadic half costs at most 1/2000. The lower half satisfies
the same conditions with floor(M/2) as upper endpoint. -/
private lemma largePrimeMass (k : ℕ) {M : ℕ} {T : Finset ℕ}
    (h : ∀ p ∈ T, p.Prime ∧ 2 ^ 8000 ≤ p ∧ p ≤ M ∧ M < 2 ^ k * p) :
    rowMass T ≤ (k : ℚ) / 2000 := by
  induction k generalizing M T with
  | zero =>
    have empty : T = ∅ := eq_empty_of_forall_notMem fun p hp ↦ by
      have hlt := (h p hp).2.2.2
      rw [pow_zero, one_mul] at hlt
      exact (not_lt_of_ge (h p hp).2.2.1) hlt
    simp [empty, rowMass]
  | succ k ih =>
    by_cases emp : T = ∅
    · rw [emp, rowMass, sum_empty]
      positivity
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr emp
    have pos : 0 < M := (h a ha).1.pos.trans_le (h a ha).2.2.1
    let upper := T.filter (fun p ↦ M < 2 * p)
    let lower := T.filter (fun p ↦ ¬ M < 2 * p)
    have up : rowMass upper ≤ 1 / 2000 := by
      have card : 4000 * upper.card ≤ M := by
        refine largePrimeCard fun p hp ↦ ?_
        obtain ⟨prime, big, le, _⟩ := h p (mem_filter.mp hp).1
        exact ⟨prime, big, le⟩
      have estimate := rowMass_bound (T := upper) (K := 2) (r := 2000) pos (by decide)
        (fun _ hp ↦ (mem_filter.mp hp).2) (by
          simpa only [show (2000 : ℕ) * 2 = 4000 by decide] using card)
      exact_mod_cast estimate
    have lo : rowMass lower ≤ (k : ℚ) / 2000 := by
      refine ih (M := M / 2) fun p hp ↦ ?_
      obtain ⟨ht, hle⟩ := mem_filter.mp hp
      obtain ⟨prime, big, _, hlt⟩ := h p ht
      refine ⟨prime, big, (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ?_,
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr ?_⟩
      · rw [mul_comm]
        exact le_of_not_gt hle
      · rwa [pow_succ, mul_right_comm] at hlt
    have split : rowMass upper + rowMass lower = rowMass T :=
      sum_filter_add_sum_filter_not T (fun p ↦ M < 2 * p) _
    rw [← split, Nat.cast_succ]
    linarith only [up, lo]

/-- Include zero at cost zero so the pieces are ranges of powers of two. -/
private lemma dyadicHarmonic (k : ℕ) : rowMass (range (2 ^ k)) ≤ (k : ℚ) := by
  induction k with
  | zero => norm_num [rowMass]
  | succ k ih =>
    have hp : 0 < ((2 ^ k : ℕ) : ℚ) := by positivity
    have tail : (∑ j ∈ range (2 ^ k), 1 / ((2 ^ k + j : ℕ) : ℚ)) ≤ 1 := by
      calc
        _ ≤ ∑ _j ∈ range (2 ^ k), 1 / ((2 ^ k : ℕ) : ℚ) := by
          refine sum_le_sum fun j _ ↦ one_div_le_one_div_of_le hp ?_
          exact_mod_cast (Nat.le_add_right (2 ^ k) j)
        _ = 1 := by
          rw [sum_const, card_range, nsmul_eq_mul]
          exact mul_one_div_cancel hp.ne'
    rw [rowMass, pow_succ, mul_two, sum_range_add, Nat.cast_succ]
    exact add_le_add ih tail

/-- Repeated products in the covering rectangle can only increase the bound. -/
private lemma rowsMass {T S : Finset ℕ}
    (cover : ∀ n ∈ S, ∃ q ∈ T, ∃ j : ℕ, j < 2 ^ 21 ∧ q * j = n) :
    rowMass S ≤ rowMass T * 21 := by
  let rect := T ×ˢ range (2 ^ 21)
  let pair := fun a : ℕ × ℕ ↦ a.1 * a.2
  have sub : S ⊆ rect.image pair := by
    intro n hn
    obtain ⟨q, hq, j, hj, eq⟩ := cover n hn
    exact mem_image.mpr ⟨(q, j), mem_product.mpr ⟨hq, mem_range.mpr hj⟩, eq⟩
  calc
    rowMass S ≤ rowMass (rect.image pair) :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ ↦ by positivity
    _ ≤ ∑ a ∈ rect, 1 / (pair a : ℚ) :=
      sum_image_le_of_nonneg (f := fun n : ℕ ↦ 1 / (n : ℚ)) fun _ _ ↦ by positivity
    _ = rowMass T * rowMass (range (2 ^ 21)) := by
      unfold rect rowMass
      rw [sum_product, sum_mul_sum]
      simp only [pair, Nat.cast_mul, div_mul_div_comm, one_mul]
    _ ≤ rowMass T * 21 := by
      apply mul_le_mul_of_nonneg_left _ (rowMass_nonneg T)
      exact_mod_cast dyadicHarmonic 21

/-- For one base, the smallest eligible exponent suffices. The fallback
is never used at a site whose exponent witnesses eligibility. -/
private noncomputable def firstPower (M p : ℕ) : ℕ := by
  classical
  exact if h : ∃ e : ℕ, M < (2 ^ 20 + 1) * p ^ e then p ^ Nat.find h else M + 1

private lemma firstPower_large (M p : ℕ) : M < (2 ^ 20 + 1) * firstPower M p := by
  unfold firstPower
  split
  · rename_i found
    exact Nat.find_spec found
  · omega

private lemma firstPower_dvd {M p e : ℕ} (h : M < (2 ^ 20 + 1) * p ^ e) :
    firstPower M p ∣ p ^ e := by
  unfold firstPower
  rw [dif_pos (show ∃ j : ℕ, M < (2 ^ 20 + 1) * p ^ j from ⟨e, h⟩)]
  exact pow_dvd_pow p (Nat.find_min' _ h)

private lemma rootLarge {B M : ℕ} (big : 2 ^ 17000 ≤ M) (hB : M < (B + 1) ^ 2) :
    2 ^ 8500 ≤ B := by
  by_contra! h
  have bad : (B + 1) ^ 2 ≤ M := calc
    (B + 1) ^ 2 ≤ ((2 : ℕ) ^ 8500) ^ 2 := Nat.pow_le_pow_left h _
    _ = 2 ^ (8500 * 2) := (pow_mul (2 : ℕ) 8500 2).symm
    _ = 2 ^ 17000 := congrArg (fun k : ℕ ↦ (2 : ℕ) ^ k) (by decide : 8500 * 2 = 17000)
    _ ≤ M := big
  exact (not_le_of_gt hB) bad

private lemma firstPowerMass {B M : ℕ} (b : 2 ^ 8500 ≤ B) (hM : 0 < M) (hb : B ^ 2 ≤ M) :
    rowMass ((Nat.primesLE B).image (firstPower M)) ≤ 1 / 1000 := by
  let T := (Nat.primesLE B).image (firstPower M)
  have card : T.card ≤ B := by
    refine (card_image_le.trans (Nat.primesLE_card_eq_primeCounting B).le).trans ?_
    have := smallPrimeCount b
    omega
  have scale : 1000 * (2 ^ 20 + 1) ≤ B := calc
    1000 * (2 ^ 20 + 1) ≤ 2000 * 2 ^ 20 := by decide
    _ ≤ B := primeScale (i := 20) (by decide : 11 + 20 ≤ 8500) b
  have size : 1000 * (2 ^ 20 + 1) * T.card ≤ M :=
    (Nat.mul_le_mul scale card).trans (by simpa only [pow_two] using hb)
  have large : ∀ q ∈ T, M < (2 ^ 20 + 1) * q := by
    intro q hq
    obtain ⟨p, _, rfl⟩ := mem_image.mp hq
    exact firstPower_large M p
  exact_mod_cast rowMass_bound hM (by decide : 0 < 1000) large size

private lemma shortCofactor {q n M : ℕ} (hn : n ≤ M) (dvd : q ∣ n)
    (cut : M < (2 ^ 20 + 1) * q) : ∃ j : ℕ, j < 2 ^ 21 ∧ q * j = n := by
  obtain ⟨j, eq⟩ := dvd
  have pos : 0 < q := Nat.pos_of_ne_zero fun hz ↦ by simp [hz] at cut
  have bound : q * j < q * (2 ^ 20 + 1) := by
    rw [← eq, mul_comm q]
    exact hn.trans_lt cut
  exact ⟨j, ((Nat.mul_lt_mul_left pos).mp bound).trans_le (by decide), eq.symm⟩

private lemma shortEstimate {B M : ℕ} {S : Finset ℕ} (big : 2 ^ 17000 ≤ M) (hb : B ^ 2 ≤ M)
    (hB : M < (B + 1) ^ 2)
    (sites : ∀ n ∈ S, 2 ≤ n ∧ n ≤ M ∧ ∃ p e : ℕ,
      p.Prime ∧ 0 < e ∧ p ^ e ∣ n ∧ M < (2 ^ 20 + 1) * p ^ e) :
    rowMass S + 4 * (Nat.primeCounting B : ℚ) / B ≤ 491 / 2000 := by
  have b := rootLarge big hB
  have bp : 0 < B := (pow_pos (by decide : (0 : ℕ) < 2) 8500).trans_le b
  have mp : 0 < M := (pow_pos (by decide : (0 : ℕ) < 2) 17000).trans_le big
  let low := (Nat.primesLE B).image (firstPower M)
  let high := (Nat.primesLE M).filter (fun p ↦ B < p ∧ M < (2 ^ 20 + 1) * p)
  have cover : ∀ n ∈ S, ∃ q ∈ low ∪ high, ∃ j : ℕ, j < 2 ^ 21 ∧ q * j = n := by
    intro n hn
    obtain ⟨h2, le, p, e, prime, pos, dvd, cut⟩ := sites n hn
    by_cases small : p ≤ B
    · have mem : p ∈ Nat.primesLE B := Nat.mem_primesLE.mpr ⟨small, prime⟩
      exact ⟨firstPower M p, mem_union.mpr (.inl (mem_image_of_mem _ mem)),
        shortCofactor le ((firstPower_dvd cut).trans dvd) (firstPower_large _ _)⟩
    · -- Larger prime bases cannot occur to exponent two or more below M.
      have pe := (Nat.le_of_dvd (show 0 < n by omega) dvd).trans le
      have e1 : e = 1 := by
        by_contra ne
        have p2 : (B + 1) ^ 2 ≤ p ^ e :=
          (Nat.pow_le_pow_left (lt_of_not_ge small : B < p) 2).trans
            (Nat.pow_le_pow_right prime.pos (by omega))
        exact (not_le_of_gt hB) (p2.trans pe)
      rw [e1, pow_one] at pe dvd cut
      have mem : p ∈ high := mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨pe, prime⟩, lt_of_not_ge small, cut⟩
      exact ⟨p, mem_union.mpr (.inr mem), shortCofactor le dvd cut⟩
  have highMass : rowMass high ≤ 21 / 2000 := by
    have filtered : ∀ p ∈ high, p.Prime ∧ 2 ^ 8000 ≤ p ∧ p ≤ M ∧ M < 2 ^ 21 * p := by
      intro p hp
      obtain ⟨mem, greater, cut⟩ := mem_filter.mp hp
      have large : 2 ^ 8000 ≤ B :=
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 2000)).trans
          (primeScale (i := 8000) (by decide : 11 + 8000 ≤ 8500) b)
      exact ⟨Nat.prime_of_mem_primesLE mem, large.trans greater.le, Nat.le_of_mem_primesLE mem,
        cut.trans_le (Nat.mul_le_mul_right p (by decide : 2 ^ 20 + 1 ≤ (2 : ℕ) ^ 21))⟩
    exact_mod_cast largePrimeMass 21 filtered
  have baseMass : rowMass (low ∪ high) ≤ 1 / 1000 + 21 / 2000 :=
    (rowMass_union low high).trans (add_le_add (firstPowerMass b mp hb) highMass)
  have extra : 4 * (Nat.primeCounting B : ℚ) / B ≤ 4 / 1000 := by
    have count : (1000 : ℚ) * Nat.primeCounting B ≤ (B : ℚ) := by
      exact_mod_cast smallPrimeCount b
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [count]
  linarith only [rowsMass cover, baseMass, extra]

/-- The short prime-power rows have small total reciprocal mass, with
an allowance of 4/B for each prime base at most B. -/
theorem shortSize {B M : ℕ} {S : Finset ℕ} (big : 2 ^ 17000 ≤ M) (hb : B ^ 2 ≤ M)
    (hB : M < (B + 1) ^ 2)
    (sites : ∀ n ∈ S, 2 ≤ n ∧ n ≤ M ∧ ∃ p e : ℕ,
      p.Prime ∧ 0 < e ∧ p ^ e ∣ n ∧ M < (2 ^ 20 + 1) * p ^ e) :
    (∑ n ∈ S, 1 / (n : ℚ)) + 4 * (Nat.primeCounting B : ℚ) / B < 1 / 2 := by
  exact lt_of_le_of_lt (shortEstimate big hb hB sites) (by norm_num)

/-- Distinct multiples below d*q have distinct cofactors in range d. -/
private lemma multipleCard {T : Finset ℕ} {d q : ℕ} (pos : 0 < q)
    (h : ∀ n ∈ T, q ∣ n ∧ n < d * q) : T.card ≤ d := by
  have sub : T ⊆ (range d).image (q * ·) := by
    intro n hn
    obtain ⟨⟨j, eq⟩, lt⟩ := h n hn
    rw [eq, mul_comm d] at lt
    exact mem_image.mpr ⟨j, mem_range.mpr ((Nat.mul_lt_mul_left pos).mp lt), eq.symm⟩
  exact ((card_le_card sub).trans card_image_le).trans_eq (card_range _)

/-- An arbitrary extra row. Its first part has at most 1000 terms and
the remaining terms each cost at most 1/(1000*q). No primality is used. -/
private lemma multipleMass {T : Finset ℕ} {M q : ℕ} (large : 2000000 ≤ q) (top : M < q ^ 2)
    (sites : ∀ n ∈ T, 2 ≤ n ∧ n ≤ M ∧ q ∣ n) : rowMass T ≤ 3 / 1000 := by
  have pos : 0 < q := by omega
  let early := T.filter (fun n ↦ n < 1000 * q)
  let late := T.filter (fun n ↦ ¬ n < 1000 * q)
  have first : rowMass early ≤ 1 / 1000 := by
    have card : early.card ≤ 1000 := by
      refine multipleCard pos fun n hn ↦ ?_
      obtain ⟨ht, lt⟩ := mem_filter.mp hn
      exact ⟨(sites n ht).2.2, lt⟩
    have cost : ∀ n ∈ early, q < 2 * n := by
      intro n hn
      obtain ⟨h2, _, dvd⟩ := sites n (mem_filter.mp hn).1
      have := Nat.le_of_dvd (show 0 < n by omega) dvd
      omega
    have count : 1000 * 2 * early.card ≤ q := by omega
    exact_mod_cast rowMass_bound pos (by decide : 0 < 1000) cost count
  have last : rowMass late ≤ 1 / 500 := by
    have card : late.card ≤ q := by
      refine multipleCard pos fun n hn ↦ ?_
      obtain ⟨_, le, dvd⟩ := sites n (mem_filter.mp hn).1
      exact ⟨dvd, le.trans_lt (by simpa only [pow_two] using top)⟩
    have cost : ∀ n ∈ late, 1000 * q < 2 * n := by
      intro n hn
      have := (mem_filter.mp hn).2
      omega
    have count : 500 * 2 * late.card ≤ 1000 * q := by omega
    exact_mod_cast rowMass_bound (show 0 < 1000 * q by omega) (by decide : 0 < 500) cost count
  have split : rowMass early + rowMass late = rowMass T :=
    sum_filter_add_sum_filter_not T (fun n ↦ n < 1000 * q) _
  rw [← split]
  linarith only [first, last]

/-- The same budget also allows all multiples of one further integer
q > B, independent of the number of sites in this additional row. -/
theorem augmentedSize {B M q : ℕ} {S : Finset ℕ} (big : 2 ^ 17000 ≤ M) (hb : B ^ 2 ≤ M)
    (hB : M < (B + 1) ^ 2) (hq : B < q)
    (sites : ∀ n ∈ S, 2 ≤ n ∧ n ≤ M ∧ (q ∣ n ∨ ∃ p e : ℕ,
      p.Prime ∧ 0 < e ∧ p ^ e ∣ n ∧ M < (2 ^ 20 + 1) * p ^ e)) :
    (∑ n ∈ S, 1 / (n : ℚ)) + 4 * (Nat.primeCounting B : ℚ) / B < 1 / 2 := by
  let extra := S.filter (fun n ↦ q ∣ n)
  let rest := S.filter (fun n ↦ ¬ q ∣ n)
  have b := rootLarge big hB
  have large : 2000000 ≤ q :=
    (show (2000000 : ℕ) ≤ 2000 * 2 ^ 10 by decide).trans
      ((primeScale (i := 10) (by decide : 11 + 10 ≤ 8500) b).trans hq.le)
  have top : M < q ^ 2 := hB.trans_le (Nat.pow_le_pow_left hq 2)
  have extraCost : rowMass extra ≤ 3 / 1000 := by
    refine multipleMass large top fun n hn ↦ ?_
    obtain ⟨hs, dvd⟩ := mem_filter.mp hn
    exact ⟨(sites n hs).1, (sites n hs).2.1, dvd⟩
  have base : rowMass rest + 4 * (Nat.primeCounting B : ℚ) / B ≤ 491 / 2000 := by
    refine shortEstimate big hb hB fun n hn ↦ ?_
    obtain ⟨hs, ndvd⟩ := mem_filter.mp hn
    obtain ⟨lo, hi, eligible⟩ := sites n hs
    exact ⟨lo, hi, eligible.resolve_left ndvd⟩
  have split : rowMass extra + rowMass rest = rowMass S :=
    sum_filter_add_sum_filter_not S (fun n ↦ q ∣ n) _
  change rowMass S + _ < _
  rw [← split]
  refine lt_of_le_of_lt (b := (497 : ℚ) / 2000) ?_ (by norm_num)
  linarith only [base, extraCost]

#print axioms shortSize
#print axioms augmentedSize

end Gap287.G27
