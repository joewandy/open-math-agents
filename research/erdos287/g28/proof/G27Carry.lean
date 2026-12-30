import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset

namespace Gap287.G27

/- Write r = a/d and let q be the largest power of p dividing d. Choose
0 < h < p with h a + d/q divisible by p. Then r + 1/(h q) has denominator
dividing h (d/p), so the p-exponent drops. -/

private theorem chooseMultiplier {p : ℕ} (r : ℚ) (hp : p.Prime) (hpd : p ∣ r.den) :
    ∃ h : ℕ, 0 < h ∧ h < p ∧
      (p : ℤ) ∣ (h : ℤ) * r.num + ↑(r.den / p ^ r.den.factorization p) := by
  let : Fact p.Prime := ⟨hp⟩
  let d := r.den / p ^ r.den.factorization p
  have hn : (r.num : ZMod p) ≠ 0 := by
    intro he
    have hdiv := (CharP.intCast_eq_zero_iff (ZMod p) p r.num).mp he
    exact hp.coprime_iff_not_dvd.mp (r.reduced.symm.of_dvd_left hpd)
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdiv))
  have hd : (d : ZMod p) ≠ 0 := by
    exact fun he => Nat.not_dvd_ordCompl hp r.den_ne_zero
      ((ZMod.natCast_eq_zero_iff d p).mp he)
  let a : ZMod p := -(d : ZMod p) / (r.num : ZMod p)
  have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hd) hn
  refine ⟨a.val, Nat.pos_of_ne_zero (a.val_ne_zero.mpr ha), a.val_lt, ?_⟩
  apply (CharP.intCast_eq_zero_iff (ZMod p) p _).mp
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact (congrArg (· + (d : ZMod p)) (div_mul_cancel₀ (-(d : ZMod p)) hn)).trans
    (neg_add_cancel _)

private theorem denDvdOfEqDiv {r : ℚ} (a : ℤ) {b : ℕ}
    (he : r = (a : ℚ) / b) : r.den ∣ b := by
  have h := Rat.den_dvd a b
  rw [Rat.divInt_eq_div, Int.cast_natCast, ← he] at h
  exact Int.natCast_dvd_natCast.mp h

private theorem clearFactor {r : ℚ} {p q h : ℕ}
    (hpd : p ∣ r.den) (hqd : q ∣ r.den) (hh : 0 < h)
    (hnum : (p : ℤ) ∣ (h : ℤ) * r.num + ↑(r.den / q)) :
    (r + 1 / (↑(h * q) : ℚ)).den ∣ r.den / p * h := by
  obtain ⟨k, hk⟩ := hnum
  have hp := Nat.pos_of_dvd_of_pos hpd r.den_pos
  have hq := Nat.pos_of_dvd_of_pos hqd r.den_pos
  have hdp := Nat.div_pos (Nat.le_of_dvd r.den_pos hpd) hp
  have hp' : (p : ℚ) * ↑(r.den / p) = r.den := by exact_mod_cast Nat.mul_div_cancel' hpd
  have hq' : (r.den : ℚ) = ↑(r.den / q) * (q : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hqd).symm
  have hk' : (h : ℚ) * r.num + ↑(r.den / q) = (p : ℚ) * k := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → ℚ) hk
  have he : (r + 1 / (↑(h * q) : ℚ)) * (r.den * (h : ℚ)) = p * (k : ℚ) := by
    rw [add_mul, ← mul_assoc r, Rat.mul_den_eq_num, mul_comm (r.num : ℚ), ← hk']
    congr 1
    rw [hq', Nat.cast_mul]
    field_simp
  apply denDvdOfEqDiv k
  rw [eq_div_iff (by positivity : (↑(r.den / p * h) : ℚ) ≠ 0), Nat.cast_mul (r.den / p) h]
  apply mul_left_cancel₀ (show (p : ℚ) ≠ 0 by positivity)
  calc
    _ = (r + 1 / (↑(h * q) : ℚ)) * ((p * (↑(r.den / p) : ℚ)) * h) := by ring
    _ = _ := by rw [hp']; exact he

/-- Cancel a maximal power of p by adding one unit fraction. The multiplier
is chosen strictly between 0 and p, so the new term has precisely that p-power. -/
theorem cancelLeadingPower {r : ℚ} {p : ℕ} (hp : p.Prime) (hpd : p ∣ r.den) :
    ∃ h : ℕ, 0 < h ∧ h < p ∧
      ¬ p ^ r.den.factorization p ∣
        (r + 1 / (↑(h * p ^ r.den.factorization p) : ℚ)).den := by
  let i := r.den.factorization p
  let q := p ^ i
  have hqd : q ∣ r.den := Nat.ordProj_dvd r.den p
  obtain ⟨h, hh, hlt, hmod⟩ := chooseMultiplier r hp hpd
  have hcop : q.Coprime h :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh hlt)).pow_left i
  refine ⟨h, hh, hlt, fun hnew => ?_⟩
  have hdiv := hcop.dvd_of_dvd_mul_right (hnew.trans (clearFactor hpd hqd hh hmod))
  have hbad : p ^ (i + 1) ∣ r.den := by
    rw [pow_succ']
    exact (Nat.dvd_div_iff_mul_dvd hpd).mp hdiv
  exact Nat.not_succ_le_self _ ((hp.pow_dvd_iff_le_factorization r.den_ne_zero).mp hbad)

private abbrev grid (B : ℕ) (r : ℚ) := Nat.lcm (Nat.lcmUpto B) r.den

private theorem gridPos (B : ℕ) (r : ℚ) : 0 < grid B r :=
  Nat.lcm_pos (Nat.lcmUpto_pos B) r.den_pos

private theorem powDvdUpto {B p i : ℕ} (hB : 0 < B) (hp : p.Prime) :
    p ^ i ∣ Nat.lcmUpto B ↔ p ^ i ≤ B := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero B),
    Nat.factorization_lcmUpto B hp]
  exact ⟨fun h => (Nat.pow_le_pow_right hp.pos h).trans
    (Nat.pow_log_le_self p hB.ne'), Nat.le_log_of_pow_le hp.one_lt⟩

private theorem powDvdGrid {B p i : ℕ} {r : ℚ} (hB : 0 < B) (hp : p.Prime) :
    p ^ i ∣ grid B r ↔ p ^ i ≤ B ∨ p ^ i ∣ r.den := by
  rw [← powDvdUpto hB hp, hp.pow_dvd_iff_le_factorization (gridPos B r).ne',
    hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero B),
    hp.pow_dvd_iff_le_factorization r.den_ne_zero, grid,
    Nat.factorization_lcm (Nat.lcmUpto_ne_zero B) r.den_ne_zero, Finsupp.sup_apply]
  exact le_max_iff

/-- The added denominator divides the old grid but its full p-power no longer
divides the new one. The multiplier is below p, hence already in the small grid. -/
private theorem correction {B p : ℕ} {r : ℚ} (hB : 0 < B) (hp : p.Prime) (hpB : p ≤ B)
    (hbig : B < p ^ r.den.factorization p) :
    ∃ n : ℕ, p ^ r.den.factorization p ∣ n ∧ p ^ r.den.factorization p ≤ n ∧
      n ≤ p ^ (r.den.factorization p + 1) ∧
      ¬ n ∣ Nat.lcmUpto B ∧ n ∣ grid B r ∧
      grid B (r + 1 / (n : ℚ)) ∣ grid B r ∧
      ¬ p ^ r.den.factorization p ∣ grid B (r + 1 / (n : ℚ)) := by
  let i := r.den.factorization p
  let q := p ^ i
  have hqd : q ∣ r.den := Nat.ordProj_dvd r.den p
  have hi : i ≠ 0 := by
    intro he
    change B < p ^ i at hbig
    rw [he, pow_zero] at hbig
    omega
  have hpd : p ∣ r.den := (dvd_pow_self p hi).trans hqd
  obtain ⟨h, hh, hlt, hclear⟩ := cancelLeadingPower hp hpd
  have hcop : q.Coprime h :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh hlt)).pow_left i
  have hsmall : h ∣ Nat.lcmUpto B :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hh, hlt.le.trans hpB⟩)
  have hn : h * q ∣ grid B r :=
    hcop.symm.mul_dvd_of_dvd_of_dvd (hsmall.trans (Nat.dvd_lcm_left _ _))
      (hqd.trans (Nat.dvd_lcm_right _ _))
  refine ⟨h * q, dvd_mul_left q h, Nat.le_mul_of_pos_left q hh, ?_, ?_, hn, ?_, ?_⟩
  · rw [pow_succ, mul_comm h]
    exact Nat.mul_le_mul_left q hlt.le
  · intro hd
    exact hbig.not_ge ((powDvdUpto hB hp).mp ((dvd_mul_left q h).trans hd))
  · have hf : (1 / (↑(h * q) : ℚ)).den ∣ h * q := denDvdOfEqDiv 1 (by simp)
    exact Nat.lcm_dvd (Nat.dvd_lcm_left _ _) ((Rat.add_den_dvd_lcm _ _).trans
      (Nat.lcm_dvd (Nat.dvd_lcm_right _ _) (hf.trans hn)))
  · intro he
    exact hclear (((powDvdGrid hB hp).mp he).resolve_left hbig.not_ge)

/- For each prime, charge at most 2/B. If its largest power q in the
grid drops by a factor of at least two, the charge falls by at least 1/q
whenever q > B. This accounts for repeated carries at the same prime. -/
private def allowance (B q : ℕ) : ℚ :=
  max 0 (2 / (B : ℚ) - 1 / (q : ℚ))

private def charge (B N p : ℕ) : ℚ := allowance B (p ^ N.factorization p)

private def budget (B N : ℕ) : ℚ := ∑ p ∈ Nat.primesLE B, charge B N p

private theorem allowanceStep {B q q' n : ℕ} (hB : 0 < B) (hq' : 0 < q')
    (hbig : B < q) (hsmall : 2 * q' ≤ q) (hcost : q ≤ n) :
    1 / (n : ℚ) + allowance B q' ≤ allowance B q := by
  have hq : 0 < (q : ℚ) := by exact_mod_cast hB.trans hbig
  have hsmall' : 2 / (q : ℚ) ≤ 1 / (q' : ℚ) := by
    rw [div_le_div_iff₀ hq (by positivity), one_mul]
    exact_mod_cast hsmall
  have hcost' : 1 / (n : ℚ) ≤ 1 / (q : ℚ) :=
    one_div_le_one_div_of_le hq (by exact_mod_cast hcost)
  have hbig' : 1 / (q : ℚ) ≤ 1 / (B : ℚ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hbig.le)
  unfold allowance
  refine le_trans ?_ (le_max_right _ _)
  rw [add_max]
  have hB2 : 2 / (B : ℚ) = 1 / (B : ℚ) + 1 / (B : ℚ) := by ring
  have hq2 : 2 / (q : ℚ) = 1 / (q : ℚ) + 1 / (q : ℚ) := by ring
  exact max_le (by linarith only [hB2, hcost', hbig'])
    (by linarith only [hq2, hcost', hsmall'])

private theorem budgetNonneg (B N : ℕ) : 0 ≤ budget B N :=
  sum_nonneg fun _ _ => le_max_left _ _

private theorem budgetLe (B N : ℕ) :
    budget B N ≤ 2 * (Nat.primeCounting B : ℚ) / B := by
  unfold budget
  calc
    _ ≤ ∑ _p ∈ Nat.primesLE B, 2 / (B : ℚ) := by
      refine sum_le_sum fun p _ => ?_
      exact max_le (by positivity) (sub_le_self _ (by positivity))
    _ = _ := by rw [sum_const, Nat.primesLE_card_eq_primeCounting, nsmul_eq_mul]; ring

private theorem budgetStep {B N N' p n : ℕ} (hB : 0 < B) (hN : 0 < N) (hN' : 0 < N')
    (hdiv : N' ∣ N) (hp : p.Prime) (hpB : p ≤ B)
    (hbig : B < p ^ N.factorization p) (hcost : p ^ N.factorization p ≤ n)
    (hdrop : ¬ p ^ N.factorization p ∣ N') :
    1 / (n : ℚ) + budget B N' ≤ budget B N := by
  have hmem := Nat.mem_primesLE.mpr ⟨hpB, hp⟩
  have hlt : N'.factorization p < N.factorization p :=
    lt_of_not_ge (fun he => hdrop ((hp.pow_dvd_iff_le_factorization hN'.ne').mpr he))
  have hsmall : 2 * p ^ N'.factorization p ≤ p ^ N.factorization p := calc
    _ ≤ p * p ^ N'.factorization p := Nat.mul_le_mul_right _ hp.two_le
    _ = p ^ (N'.factorization p + 1) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hp.pos hlt
  rw [budget, budget, ← add_sum_erase _ (charge B N') hmem,
    ← add_sum_erase _ (charge B N) hmem, ← add_assoc]
  refine add_le_add (allowanceStep hB (Nat.ordProj_pos N' p) hbig hsmall hcost) ?_
  refine sum_le_sum fun t ht => ?_
  have htpos := (Nat.prime_of_mem_primesLE (mem_of_mem_erase ht)).pos
  have hpow : t ^ N'.factorization t ≤ t ^ N.factorization t :=
    Nat.pow_le_pow_right htpos ((Nat.factorization_le_iff_dvd hN'.ne' hN.ne').mpr hdiv t)
  have hpos : 0 < ((t ^ N'.factorization t : ℕ) : ℚ) := by
    exact_mod_cast Nat.ordProj_pos N' t
  exact max_le_max le_rfl
    (sub_le_sub_left (one_div_le_one_div_of_le hpos (by exact_mod_cast hpow)) _)

private theorem carryAux {B M : ℕ} (hB : 6 ≤ B) (hM : M < (B + 1) ^ 2)
    (N : ℕ) (r : ℚ) (hN : grid B r = N)
    (hfit : ∀ p i : ℕ, p.Prime → B < p ^ i → p ^ i ∣ r.den → p ^ (i + 1) ≤ M) :
    ∃ C : Finset ℕ,
      (∀ n ∈ C, 2 ≤ n ∧ n ≤ M ∧ ¬ n ∣ Nat.lcmUpto B ∧ n ∣ grid B r) ∧
      (∑ n ∈ C, 1 / (n : ℚ)) ≤ budget B (grid B r) ∧
      (r + ∑ n ∈ C, 1 / (n : ℚ)).den ∣ Nat.lcmUpto B := by
  induction N using Nat.strongRecOn generalizing r with
  | ind N ih =>
    subst N
    have hb : 0 < B := by omega
    by_cases hr : r.den ∣ Nat.lcmUpto B
    · exact ⟨∅, by simp, by simpa using budgetNonneg B (grid B r), by simpa using hr⟩
    -- An excess exponent in the reduced denominator is also maximal in the grid.
    obtain ⟨p, h⟩ := not_forall.mp
      (mt (Nat.factorization_prime_le_iff_dvd r.den_ne_zero (Nat.lcmUpto_ne_zero B)).mp hr)
    obtain ⟨hp, hgt⟩ := Classical.not_imp.mp h
    have hbig : B < p ^ r.den.factorization p := by
      refine lt_of_not_ge fun he => hgt ?_
      rw [Nat.factorization_lcmUpto B hp]
      exact Nat.le_log_of_pow_le hp.one_lt he
    have hmax : (grid B r).factorization p = r.den.factorization p := by
      rw [grid, Nat.factorization_lcm (Nat.lcmUpto_ne_zero B) r.den_ne_zero,
        Finsupp.sup_apply, sup_eq_right.mpr (lt_of_not_ge hgt).le]
    have hbound := hfit p _ hp hbig (Nat.ordProj_dvd r.den p)
    have hpB : p ≤ B := by
      by_contra! hlarge
      rw [pow_succ] at hbound
      apply hM.not_ge
      rw [pow_two]
      exact (Nat.mul_le_mul hbig hlarge).trans hbound
    obtain ⟨n, hqn, hcost, hu, hnsmall, hn, hdiv, hdrop⟩ := correction hb hp hpB hbig
    let s := r + 1 / (n : ℚ)
    have hlt : grid B s < grid B r := by
      refine lt_of_le_of_ne (Nat.le_of_dvd (gridPos B r) hdiv) fun he => hdrop ?_
      rw [he]
      exact (Nat.ordProj_dvd r.den p).trans (Nat.dvd_lcm_right _ _)
    -- Every large prime power still present must come from the original denominator.
    have hfit' : ∀ t j : ℕ, t.Prime → B < t ^ j → t ^ j ∣ s.den → t ^ (j + 1) ≤ M := by
      intro t j ht hlarge hd
      have hd' : t ^ j ∣ grid B r := hd.trans ((Nat.dvd_lcm_right _ _).trans hdiv)
      exact hfit t j ht hlarge (((powDvdGrid hb ht).mp hd').resolve_left hlarge.not_ge)
    obtain ⟨C, hC, hsum, hden⟩ := ih _ hlt s rfl hfit'
    -- Every future denominator divides the smaller grid, which has lost q.
    have hnew : n ∉ C := fun he => hdrop (hqn.trans (hC n he).2.2.2)
    refine ⟨insert n C, ?_, ?_, ?_⟩
    · intro k hk
      rcases mem_insert.mp hk with he | hc
      · subst k
        exact ⟨by omega, hu.trans hbound, hnsmall, hn⟩
      · obtain ⟨ha, hb', hc', hd⟩ := hC k hc
        exact ⟨ha, hb', hc', hd.trans hdiv⟩
    · rw [sum_insert hnew]
      refine (add_le_add le_rfl hsum).trans
        (budgetStep hb (gridPos B r) (gridPos B s) hdiv hp hpB ?_ ?_ ?_)
      · rwa [hmax]
      · rwa [hmax]
      · rw [hmax]; exact hdrop
    · rw [sum_insert hnew, ← add_assoc]
      exact hden

/-- Add distinct unit fractions until the reduced denominator divides lcm(1,…,B).
The new denominators are at most M, lie outside the small grid, and divide the
initial common denominator. The total added mass is at most 2π(B)/B. -/
theorem carryGrid {B M : ℕ} {r : ℚ} (hB : 6 ≤ B) (hM : M < (B + 1) ^ 2)
    (hfit : ∀ p i : ℕ, p.Prime → B < p ^ i → p ^ i ∣ r.den → p ^ (i + 1) ≤ M) :
    ∃ C : Finset ℕ,
      (∀ n ∈ C, 2 ≤ n ∧ n ≤ M ∧ ¬ n ∣ Nat.lcmUpto B ∧
        n ∣ Nat.lcm (Nat.lcmUpto B) r.den) ∧
      (∑ n ∈ C, 1 / (n : ℚ)) ≤ 2 * (Nat.primeCounting B : ℚ) / B ∧
      (r + ∑ n ∈ C, 1 / (n : ℚ)).den ∣ Nat.lcmUpto B := by
  obtain ⟨C, hs, hm, hd⟩ := carryAux hB hM _ r rfl hfit
  exact ⟨C, hs, hm.trans (budgetLe _ _), hd⟩

#print axioms cancelLeadingPower
#print axioms carryGrid

end Gap287.G27
