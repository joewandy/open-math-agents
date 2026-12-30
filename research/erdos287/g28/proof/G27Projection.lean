import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An exact extension criterion on the union of complete rows. -/
namespace Gap287.G27
open Finset

def rs (F : Finset ℕ) : ℚ := ∑ n ∈ F, 1 / (n : ℚ)

def marked (R : Finset ℕ) (n : ℕ) : Prop := ∃ q ∈ R, q ∣ n

def largeRows (B : ℕ) (R : Finset ℕ) : Prop :=
  ∀ q ∈ R, B < q ∧ ∃ p i : ℕ, p.Prime ∧ 0 < i ∧ q = p^i

def patternOn (M : ℕ) (R F : Finset ℕ) : Prop :=
  ∀ n ∈ F, 2 ≤ n ∧ n ≤ M ∧ marked R n

def cancels (R F : Finset ℕ) : Prop := ∀ q ∈ R, ¬ q ∣ (rs F).den

def realizes (M : ℕ) (R F S : Finset ℕ) : Prop :=
  2 ∈ S ∧ (∀ n ∈ S, 2 ≤ n ∧ n ≤ M) ∧ rs S = 1 ∧
    (∀ n, marked R n → (n ∈ S ↔ n ∈ F))

private theorem powerInLcm {p i a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (dvd : p^i ∣ a.lcm b) : p^i ∣ a ∨ p^i ∣ b := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hb),
    Nat.factorization_lcm ha hb, Finsupp.sup_apply] at dvd
  exact (le_max_iff.mp dvd).imp (hp.pow_dvd_iff_le_factorization ha).mpr
    (hp.pow_dvd_iff_le_factorization hb).mpr

theorem smallGrid {B p i : ℕ} (hB : 0 < B) (hp : p.Prime) (big : B < p^i) :
    ¬ p^i ∣ Nat.lcmUpto B := by
  intro dvd
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _),
    Nat.factorization_lcmUpto _ hp] at dvd
  exact big.not_ge (Nat.pow_le_of_le_log hB.ne' dvd)

theorem denHit {p i : ℕ} {F : Finset ℕ} (hp : p.Prime) (hi : 0 < i)
    (dvd : p^i ∣ (rs F).den) : ∃ n ∈ F, p^i ∣ n := by
  induction F using Finset.induction with
  | empty =>
      simp [rs] at dvd
      exact (dvd.elim hp.ne_one hi.ne').elim
  | @insert a F ha ih =>
      rw [show rs (insert a F) = 1 / (a : ℚ) + rs F from sum_insert ha] at dvd
      rcases powerInLcm hp (Rat.den_ne_zero _) (Rat.den_ne_zero _)
          (dvd.trans (Rat.add_den_dvd_lcm _ _)) with h | h
      · refine ⟨a, mem_insert_self _ _, ?_⟩
        by_cases h0 : a = 0
        · simp [h0]
        rwa [one_div, Rat.inv_natCast_den_of_pos (Nat.pos_of_ne_zero h0)] at h
      obtain ⟨n, hn, hd⟩ := ih h
      exact ⟨n, mem_insert_of_mem hn, hd⟩

theorem necessaryRows {B M : ℕ} {R F S : Finset ℕ}
    (rows : largeRows B R) (sites : patternOn M R F) (valid : realizes M R F S) :
    cancels R F := by
  have sub : F ⊆ S := fun n hn => (valid.2.2.2 n (sites n hn).2.2).mpr hn
  have add : rs (S \ F) + rs F = 1 := (sum_sdiff sub).trans valid.2.2.1
  have eq : rs F = 1 - rs (S \ F) := eq_sub_of_add_eq (add_comm _ _ |>.trans add)
  intro q hq dvd
  obtain ⟨p, i, hp, hi, rfl⟩ := (rows q hq).2
  rw [eq, Rat.ofNat_sub_den] at dvd
  obtain ⟨n, hn, hd⟩ := denHit hp hi dvd
  exact (mem_sdiff.mp hn).2 ((valid.2.2.2 n ⟨_, hq, hd⟩).mp (mem_sdiff.mp hn).1)

/-- Also allow the very last denominator if it lies on the small grid. -/
def onGridOrRow (B M : ℕ) (R F : Finset ℕ) : Prop :=
  ∀ n ∈ F, 2 ≤ n ∧ n ≤ M ∧ (marked R n ∨ (n = M ∧ n ∣ Nat.lcmUpto B))

private theorem fitsByRows {B M : ℕ} {R F : Finset ℕ}
    (hb : 6 ≤ B) (hM : M < (B+1)^2)
    (rows : largeRows B R) (sites : onGridOrRow B M R F) (ok : cancels R F)
    (p i : ℕ) (hp : p.Prime) (hbig : B < p^i) (hd : p^i ∣ (rs F).den) :
    p^(i+1) ≤ M := by
  have hi : 0 < i := Nat.pos_of_ne_zero (fun e => by rw [e,pow_zero] at hbig; omega)
  obtain ⟨n, hn, hpn⟩ := denHit hp hi hd
  obtain ⟨hn2, hnM, mark⟩ := sites n hn
  obtain ⟨q, hq, hqn⟩ := mark.resolve_right
    (fun h => smallGrid (by omega : 0 < B) hp hbig (hpn.trans h.2))
  obtain ⟨hbq, r, j, hr, _, rfl⟩ := rows q hq
  have eq : p = r := by
    by_contra diff
    have le := Nat.le_of_dvd (show 0 < n by omega)
      ((Nat.coprime_pow_primes i j hp hr diff).mul_dvd_of_dvd_of_dvd hpn hqn)
    exact hM.not_ge (by rw [sq]; exact (Nat.mul_le_mul hbig hbq).trans (le.trans hnM))
  subst r
  have hij : i < j := lt_of_not_ge (fun h => ok _ hq ((pow_dvd_pow _ h).trans hd))
  exact (Nat.le_of_dvd (by omega : 0 < n) ((pow_dvd_pow p hij).trans hqn)).trans hnM

/-- These two arithmetic inputs are proved separately and discharged in G27Inverse. -/
def carriesAt (B M : ℕ) : Prop :=
  ∀ r : ℚ, (∀ p i : ℕ, p.Prime → B < p^i → p^i ∣ r.den → p^(i+1) ≤ M) →
    ∃ C : Finset ℕ,
      (∀ n ∈ C, 2 ≤ n ∧ n ≤ M ∧ ¬ n ∣ Nat.lcmUpto B ∧ n ∣ Nat.lcm (Nat.lcmUpto B) r.den) ∧
      rs C ≤ 2 * (Nat.primeCounting B:ℚ)/B ∧ (r + rs C).den ∣ Nat.lcmUpto B

def fillsAt (B : ℕ) : Prop :=
  ∀ r : ℚ, r.den ∣ Nat.lcmUpto B → (1:ℚ)/2 + 2 * (Nat.primeCounting B:ℚ)/B ≤ r →
    r < 1 → ∃ A : Finset ℕ, 2 ∈ A ∧
      (∀ n ∈ A, 2 ≤ n ∧ n < B^2 ∧ n ∣ Nat.lcmUpto B) ∧ rs A = r

private theorem nothingChosen {B M : ℕ} {R : Finset ℕ}
    (hb : 6 ≤ B) (lo : B^2 ≤ M) (rows : largeRows B R) :
    ∃ S, realizes M R ∅ S := by
  have hm : 6 ≤ M := by nlinarith
  let S : Finset ℕ := {2, 3, 6}
  have rangeS : ∀ n ∈ S, 2 ≤ n ∧ n ≤ 6 := by
    intro n hn
    simp [S] at hn
    omega
  refine ⟨S, by simp [S], fun n hn => ⟨(rangeS n hn).1,(rangeS n hn).2.trans hm⟩, ?_, ?_⟩
  · norm_num [rs, S]
  rintro n ⟨q, hq, hd⟩
  simp only [notMem_empty, iff_false]
  intro hn
  obtain ⟨ha,hb'⟩ := rangeS n hn
  exact (rows q hq).1.not_ge ((Nat.le_of_dvd (by omega) hd).trans (hb'.trans hb))

theorem extendPattern {B M : ℕ} {R F : Finset ℕ}
    (carry : carriesAt B M) (fill : fillsAt B)
    (hb : 6 ≤ B) (lo : B^2 ≤ M) (hi : M < (B+1)^2)
    (rows : largeRows B R) (sites : onGridOrRow B M R F)
    (room : rs F + 4 * (Nat.primeCounting B:ℚ)/B ≤ 1/2)
    (ok : cancels R F) : ∃ S, realizes M R F S ∧ F ⊆ S := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · obtain ⟨S, h⟩ := nothingChosen hb lo rows
    exact ⟨S, h, empty_subset S⟩
  obtain ⟨C, hC, cost, grid⟩ := carry (rs F) (fitsByRows hb hi rows sites ok)
  have pos : 0 < rs F := by
    apply sum_pos _ hF
    intro n hn
    have h : 0 < n := by have := (sites n hn).1; omega
    positivity
  let r := 1 - (rs F + rs C)
  have hden : r.den ∣ Nat.lcmUpto B := by simpa [r] using grid
  have hlow : 1/2 + 2 * (Nat.primeCounting B:ℚ)/B ≤ r := by
    unfold r
    rw [mul_div_assoc] at room cost ⊢
    linarith
  have hupp : r < 1 := by
    have h : 0 ≤ rs C := sum_nonneg fun n _ => by positivity
    unfold r
    linarith
  obtain ⟨A, ha, hA, eq⟩ := fill r hden hlow hupp
  have unmarked : ∀ n ∈ C ∪ A, ¬ marked R n := by
    rintro n hn ⟨q, hq, hd⟩
    obtain ⟨big, p, i, hp, _, rfl⟩ := rows q hq
    have out := smallGrid (by omega : 0 < B) hp big
    rcases mem_union.mp hn with hc | h
    · exact (powerInLcm hp (Nat.lcmUpto_ne_zero _) (Rat.den_ne_zero _)
        (hd.trans (hC n hc).2.2.2)).elim out (ok _ hq)
    exact out (hd.trans (hA n h).2.2)
  have sep : Disjoint F (C ∪ A) := by
    apply disjoint_left.mpr
    intro n hn h
    obtain ⟨eqn, dvd⟩ := (sites n hn).2.2.resolve_left (unmarked n h)
    rcases mem_union.mp h with hc | h
    · exact (hC n hc).2.2.1 dvd
    exact (hA n h).2.1.not_ge (lo.trans eqn.ge)
  have inside : Disjoint C A :=
    disjoint_left.mpr fun n hc h => (hC n hc).2.2.1 (hA n h).2.2
  refine ⟨F ∪ (C ∪ A), ⟨mem_union_right _ (mem_union_right _ ha), ?_, ?_, ?_⟩,
    subset_union_left⟩
  · intro n hn
    rcases mem_union.mp hn with h | h
    · exact ⟨(sites n h).1, (sites n h).2.1⟩
    rcases mem_union.mp h with h | h
    · exact ⟨(hC n h).1,(hC n h).2.1⟩
    exact ⟨(hA n h).1, (hA n h).2.1.le.trans lo⟩
  · unfold rs
    rw [sum_union sep, sum_union inside]
    change rs F + (rs C + rs A) = 1
    rw [eq]
    unfold r
    linarith
  intro n hn
  exact ⟨fun h => (mem_union.mp h).resolve_right (fun hc => unmarked n hc hn), mem_union_left _⟩

#print axioms smallGrid
#print axioms denHit
#print axioms necessaryRows
#print axioms extendPattern
end Gap287.G27
