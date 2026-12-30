import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite extension for Erdős 287

@joewandy, with OpenAI Codex. Apache-2.0. Lean 4.33.1 with Mathlib
0df444a360eaa60ab8c11dca51a86af692955474.

The maximum M satisfies 5^24 * 2^16945 < M ≤ 29 * 1066001^849 - 1.
The proof covers the indicated band of maxima using 38 checked intervals.
It assumes no earlier or later interval theorem. The conjecture remains open.

See Gap287.G27.missing for an uncovered pair, Gap287.G27.gap for successive
members of a finite set and Gap287.G27.orderedGap for increasing lists.
Gap287.G27.extension joins the individual exclusion intervals.

Sources and changes
* Adapted from @joewandy's research/erdos287, joewandy/open-math-agents
  at 4022b2bdc603b18e8375714306ed6c6645cea940, and the day 27 supplement
  at 3aed025906451f0923f2048fbb780d667c225023. This extraction retains
  the prime certificates, interval estimates and arithmetic checks,
  sharing one modular-power implementation. It uses the new G27 bitset
  and contact proofs and replaces the earlier list interface by a set
  formulation with a direct proof of the consecutive gap.
* Peng's prime-power exclusion argument underlies the modular row test.
  The preceding supplement credits @sloan111's day 27 work and reductions
  R1.H2.R3.H3.R2 and R1.H2.R3.H3.R2.H2.R1 in lefttosolve2/open-math-agents
  at ffebb1318fba23eb53bdfc17e93a91486048fb0e, building on @marcusbuffett
  and David Rosa. Copyright 2026 Guillaume Baud and Left to Solve
  contributors, Apache-2.0. See LICENSE and NOTICE-LTS.
-/

/-! An elementary power-of-a-prime version of Peng's exclusion lemma.
The denominator bound uses a common multiple, here a small factorial. -/
open Finset
namespace Gap287

noncomputable def mass (s : Finset ℕ) : ℝ := ∑ n ∈ s, 1 / (n : ℝ)

private def Vanishes (p : ℕ) (x : ℝ) : Prop :=
  ∃ b a : ℕ, ¬p ∣ b ∧ b * x = ((p * a : ℕ) : ℝ)

private lemma vanish_add {p : ℕ} (hp : p.Prime) {x y : ℝ}
    (hx : Vanishes p x) (hy : Vanishes p y) : Vanishes p (x + y) := by
  obtain ⟨b,a,hb,h⟩ := hx
  obtain ⟨d,c,hd,g⟩ := hy
  refine ⟨b*d, a*d + c*b, fun h' => (hp.dvd_mul.mp h').elim hb hd, ?_⟩
  push_cast at *
  linear_combination (d:ℝ) * h + (b:ℝ) * g

private lemma vanish_sum {p : ℕ} (hp : p.Prime) {s : Finset ℕ} {f : ℕ → ℝ}
    (h : ∀ n ∈ s, Vanishes p (f n)) : Vanishes p (∑ n ∈ s, f n) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,0,hp.not_dvd_one,by simp⟩
  | @insert n s hn ih =>
    rw [sum_insert hn]
    exact vanish_add hp (h n (mem_insert_self ..)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

private lemma vanish_term {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (e D : ℕ)
    (hd : ¬p^e ∣ n) : Vanishes p ((p:ℝ)^e * D * (1 / n)) := by
  induction e generalizing n with
  | zero => simp at hd
  | succ e ih =>
    by_cases h : p ∣ n
    · obtain ⟨m,rfl⟩ := h
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      rw [pow_succ', Nat.mul_dvd_mul_iff_left hp.pos] at hd
      convert ih hm hd using 1
      have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
      push_cast
      field_simp
      ring
    · refine ⟨n,p^e*D,h,?_⟩
      push_cast
      rw [pow_succ]
      field_simp

/-- The common denominator can be chosen after the cofactors are known.
Taking a larger common multiple also works. -/
theorem row_dvd {s : Finset ℕ} (hs : mass s = 1) (hpos : ∀ n ∈ s, 0 < n)
    {p e D : ℕ} (hp : p.Prime) (he : 0 < e)
    (hD : ∀ n ∈ s, p^e ∣ n → n / p^e ∣ D) :
    p ∣ ∑ n ∈ s.filter (fun n => p^e ∣ n), D / (n / p^e) := by
  let d := p^e
  let A := s.filter (fun n => d ∣ n)
  let T := ∑ n ∈ A, D / (n / d)
  have link (n : ℕ) (hn : n ∈ A) : D / (n/d) * n = d * D := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    have hdiv : n / d ∣ D := hD n h₁ h₂
    calc
      _ = D / (n/d) * ((n/d) * d) :=
        congrArg (D / (n/d) * ·) (Nat.div_mul_cancel (mem_filter.mp hn).2).symm
      _ = d * D := by rw [← mul_assoc, Nat.div_mul_cancel hdiv, mul_comm]
  let f (n : ℕ) : ℝ := (p:ℝ)^e * D * (1 / n)
  have eqT : ∑ n ∈ A, f n = T := by
    simp only [T, Nat.cast_sum]
    refine sum_congr rfl fun n hn => ?_
    have h : (0:ℝ) < n := by exact_mod_cast hpos n (mem_filter.mp hn).1
    dsimp [f]
    rw [← mul_div_assoc, mul_one, div_eq_iff h.ne', eq_comm]
    exact_mod_cast link n hn
  have eqS : ∑ n ∈ s, f n = ((d * D : ℕ) : ℝ) := by
    simp only [f, ← mul_sum, show ∑ n ∈ s, 1 / (n:ℝ) = 1 from hs, mul_one,
      Nat.cast_mul, d, Nat.cast_pow]
  have rem := vanish_sum (f := f) (s := s.filter (fun n => ¬ d ∣ n)) hp
    (fun n hn => vanish_term hp (hpos n (mem_filter.mp hn).1) e D (mem_filter.mp hn).2)
  obtain ⟨b,a,hb,h⟩ := rem
  have split := sum_filter_add_sum_filter_not s (fun n => d ∣ n) f
  rw [eqT, eqS] at split
  have hrel : b*T+p*a=b*(d*D) := by
    have ht : (b:ℝ)*T+↑(p*a : ℕ)=b*↑(d*D : ℕ) := by
      rw [← h, ← mul_add, split]
    exact_mod_cast ht
  have dv : p ∣ b * (d * D) := dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_pow_self p (ne_of_gt he)) D) b
  rw [← hrel] at dv
  have ht : p ∣ T := (hp.dvd_mul.mp
    ((Nat.dvd_add_iff_left (dvd_mul_right p a)).mpr dv)).resolve_left hb
  exact ht

/-- Exclude all multiples of a large prime power using only a small bound
on the number of possible cofactors. The proof does not assume small gaps. -/
theorem absent {s : Finset ℕ} (hs : mass s = 1) (hpos : ∀ n ∈ s, 0 < n)
    {p e K : ℕ} (hp : p.Prime) (he : 0 < e)
    (hK : ∀ n ∈ s, n < p^e * (K+1))
    (hsmall : K * K.factorial < p) :
    ∀ n ∈ s, ¬p^e ∣ n := by
  let d := p^e
  let D := K.factorial
  let A := s.filter (fun n => d ∣ n)
  have dpos : 0 < d := pow_pos hp.pos _
  have Dpos : 0 < D := Nat.factorial_pos K
  have bounds (n : ℕ) (hn : n ∈ A) : n/d ∈ Icc 1 K := by
    obtain ⟨hn',hd⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le dpos).2 (by
      rw [one_mul]; exact Nat.le_of_dvd (hpos _ hn') hd),
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul dpos).mpr (by
        rw [Nat.mul_comm]; exact hK _ hn'))⟩
  have inj : Set.InjOn (fun n => n/d) ↑A := by
    intro a ha b hb hab
    change a/d = b/d at hab
    rw [← Nat.div_mul_cancel (show d ∣ a from (mem_filter.mp ha).2),
        ← Nat.div_mul_cancel (show d ∣ b from (mem_filter.mp hb).2), hab]
  have ca : A.card ≤ K := by
    simpa using card_le_card_of_injOn (fun n => n/d) (fun n => bounds n) inj
  let T := ∑ n ∈ A, D / (n / d)
  have thin : T < p := calc
    T ≤ A.card * D := by
      simpa using sum_le_card_nsmul A (fun n => D / (n / d)) D (fun _ _ => Nat.div_le_self ..)
    _ ≤ K * D := Nat.mul_le_mul_right _ ca
    _ < p := hsmall
  have ht : p ∣ T := row_dvd hs hpos hp he (fun n hn hd => by
    obtain ⟨lo,hi⟩ := mem_Icc.mp (bounds n (mem_filter.mpr ⟨hn,hd⟩))
    exact Nat.dvd_factorial lo hi)
  intro n hn hd
  have hm : n ∈ A := mem_filter.mpr ⟨hn,hd⟩
  obtain ⟨lo,hi⟩ := mem_Icc.mp (bounds n hm)
  have hx : 0 < D / (n/d) :=
    Nat.div_pos (Nat.le_of_dvd Dpos (Nat.dvd_factorial lo hi)) lo
  exact thin.not_ge (Nat.le_of_dvd (hx.trans_le (single_le_sum
    (f := fun i => D / (i/d)) (fun _ _ => Nat.zero_le _) hm)) ht)
end Gap287

namespace Gap287
open Real Finset

private lemma log_increment {n : ℕ} (hn : 0 < n) :
    log (↑(n+1:ℕ)) - log n ≤ 1/(n:ℝ) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← log_div (by positivity) h.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  push_cast
  field_simp
  linarith

private lemma log_lower {m M : ℕ} (hpos : 0 < m) (hM : m ≤ M) :
    log (↑(M+1:ℕ)) - log m ≤ ∑ n ∈ Icc m M, 1/(n:ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simpa only [Icc_self, sum_singleton] using log_increment hpos
  | succ M hm ih =>
    rw [sum_Icc_succ_top (by omega)]
    linarith [log_increment (show 0 < M+1 by omega)]

/-- Cover the full interval by the original terms and their successors.
Their combined mass is at most two. -/
theorem first_above {A : Finset ℕ} {m M : ℕ} (hpos : 0 < m) (hM : m ≤ M)
    (hrange : ∀ n ∈ A, m ≤ n ∧ n ≤ M) (hm : m ∈ A)
    (hpairs : ∀ n, m ≤ n → n < M → n ∈ A ∨ n+1 ∈ A)
    (h1 : ∑ n ∈ A, 1/(n:ℝ) = 1) : 13533*M < 100000*m := by
  let B := A.image (fun n => n+1)
  let f (n : ℕ) : ℝ := 1/(n:ℝ)
  have hsub : Icc m M ⊆ A ∪ B := by
    intro n hn
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hn
    apply mem_union.mpr
    by_cases he : m = n
    · exact Or.inl (he ▸ hm)
    rcases hpairs (n-1) (by omega) (by omega) with hl|hr
    · exact Or.inr (mem_image.mpr ⟨n-1,hl,by omega⟩)
    · exact Or.inl (by rwa [Nat.sub_add_cancel (by omega)] at hr)
  have hb : ∑ n ∈ B, f n ≤ ∑ n ∈ A, f n := by
    unfold B
    rw [sum_image (fun i _ j _ h => Nat.add_right_cancel h)]
    refine sum_le_sum fun i hi => one_div_le_one_div_of_le ?_ ?_
    · exact_mod_cast hpos.trans_le (hrange _ hi).1
    · exact_mod_cast Nat.le_succ i
  have hnn : 0 ≤ ∑ n ∈ A ∩ B, f n := sum_nonneg (by intros; dsimp [f]; positivity)
  have hh : log ↑(M+1:ℕ) - log m ≤ 2 := by
    apply (log_lower hpos hM).trans
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)).trans ?_
    change ∑ n ∈ A ∪ B, f n ≤ 2
    change ∑ n ∈ A, f n = 1 at h1
    linarith only [h1,hb,hnn,sum_union_inter (s₁ := A) (s₂ := B) (f := f)]
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hpos
  rw [← log_div (by positivity) hm'.ne', log_le_iff_le_exp (by positivity),
      div_le_iff₀ hm'] at hh
  have he : exp 2 ≤ 7.3891 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [exp_one_lt_d9, exp_pos 1]
  have ht : 13533*(M:ℝ) < 100000*(m:ℝ) := by
    push_cast at hh
    linarith [mul_le_mul_of_nonneg_right he hm'.le]
  exact_mod_cast ht
end Gap287

namespace Gap287.G23.RenewRow

open Finset
set_option exponentiation.threshold 10000

variable {K D : ℕ}

structure Cap (K D : ℕ) : Prop where
  pos : 0 < D
  clears : ∀ j : ℕ, 1 ≤ j → j ≤ K → j ∣ D

def check (D : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => decide (Nat.mod D (n+1) = 0) && check D n

theorem check_sound (h : check D K = true) :
    ∀ j : ℕ, 1 ≤ j → j ≤ K → j ∣ D := by
  induction K with
  | zero => intro j _ _; omega
  | succ n ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at h
    intro j hj hu
    rcases Nat.eq_or_lt_of_le hu with rfl | lt
    · exact Nat.dvd_of_mod_eq_zero h.1
    · exact ih h.2 j hj (Nat.le_of_lt_succ lt)
end Gap287.G23.RenewRow

namespace Gap287.G23.CubicPrime

-- Modular powering and the order calculation adapt the checked
-- prefix certificate in sloan/finite/Prefix.lean, lines 20–104.
/-- Six modular squarings per digit. Using the primitive Nat operations
    allows reduction of certificates directly in the kernel. -/
def digits (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, d =>
    -- Compute y^64 * a^(d%64) mod n, reducing after each square.
    Nat.mod (Nat.mul
      (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
        (Nat.mod (Nat.pow (Nat.mod (Nat.pow (digits n a j (Nat.div d 64)) 2) n)
          2) n) 2) n) 2) n) 2) n) 2)
      (Nat.pow a (Nat.mod d 64))) n

private theorem digits_spec (n a j d : ℕ) (hn : 1 < n) (hd : d < 64 ^ j) :
    digits n a j d = a^d % n := by
  induction j generalizing d with
  | zero =>
    have : d = 0 := by simpa using hd
    simp [this, digits, Nat.mod_eq_of_lt hn]
  | succ j ih =>
    rw [pow_succ] at hd
    have hi : d / 64 < 64 ^ j := by omega
    rw [digits]
    change (((((((digits n a j (d/64))^2 % n)^2 % n)^2 % n)^2 % n)^2 % n)^2 *
      a^(d%64)) % n = _
    rw [ih _ hi, Nat.mul_mod]
    simp only [← Nat.pow_mod, ← pow_mul, Nat.mul_assoc]
    rw [← Nat.mul_mod, ← pow_add]
    exact congrArg (fun e => a^e % n) (Nat.div_add_mod' d 64)

def mp (n a d : ℕ) : ℕ := digits n a (d.log2/6+1) d

theorem mp_spec {n : ℕ} (hn : 1 < n) (a d : ℕ) : mp n a d = a^d % n := by
  apply digits_spec _ _ _ _ hn
  rw [show (64:ℕ) = 2^6 by decide, ← pow_mul]
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- In the smaller range the prime divisors are already too large
for a composite. No discriminant test is needed there. -/
theorem square_range {q F : ℕ} (hq : 1 < q) (cap : q ≤ F^2)
    (all : ∀ r : ℕ, r.Prime → r ∣ q → F ∣ r - 1) : q.Prime := by
  by_contra composite
  have hr := Nat.minFac_prime (by omega : q ≠ 1)
  have hd := all q.minFac hr (Nat.minFac_dvd q)
  have large := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hd
  have gt : F < q.minFac := by have := hr.one_lt; omega
  exact (Nat.pow_lt_pow_left gt (by decide : (2 : ℕ) ≠ 0)).not_ge
    ((Nat.minFac_sq_le_self (by omega) composite).trans cap)
end Gap287.G23.CubicPrime

namespace Gap287.G24
open G23.CubicPrime

/-- The order argument only uses the reduction modulo r of each
    certificate congruence. -/
theorem reducePower {q r : ℕ} (hq : 1 < q) (hd : r ∣ q) (a b : ℕ) :
    (mp q a b : ZMod r) = (a : ZMod r)^b := by
  rw [mp_spec hq, ← Nat.cast_pow]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.mod_mod_of_dvd _ hd)

theorem orderDivisor {q p t a h r : ℕ} (hq : 1 < q) (hp : p.Prime)
    (ht : 0 < t) (hh : h = mp q a (p^(t-1))) (pos : 0 < h)
    (cop : Nat.Coprime (h-1) q) (test : mp q h p = 1)
    (hr : r.Prime) (hd : r ∣ q) : p^t ∣ r-1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have half : (a : ZMod r) ^ (p^(t-1)) = h := by
    rw [← reducePower hq hd, ← hh]
  have nontrivial : (h : ZMod r) ≠ 1 := by
    intro eq
    have d : r ∣ h-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_sub pos, eq, Nat.cast_one, sub_self])
    exact Nat.not_coprime_of_dvd_of_dvd hr.one_lt d hd cop
  have form : p^t = p^(t-1)*p := by rw [← pow_succ, Nat.sub_add_cancel ht]
  have full : (a : ZMod r) ^ (p^t) = 1 := by
    rw [form, pow_mul, half, ← reducePower hq hd, test, Nat.cast_one]
  have power : 0 < p^t := pow_pos hp.pos _
  have order : orderOf (a : ZMod r) = p^t := by
    apply orderOf_eq_of_pow_and_pow_div_prime power full
    intro s hs ds
    rw [(Nat.prime_dvd_prime_iff_eq hs hp).mp (hs.dvd_of_dvd_pow ds),
      form, Nat.mul_div_cancel _ hp.pos, half]
    exact nontrivial
  have unit : (a : ZMod r) ≠ 0 := by
    intro he
    rw [he, zero_pow power.ne'] at full
    exact zero_ne_one full
  rw [← order]
  exact ZMod.orderOf_dvd_card_sub_one unit

def checkPrime (q p t a : ℕ) : Bool :=
  let h := mp q a (p^(t-1))
  decide (1 < q) && decide (0 < t) && decide (q ≤ (p^t)^2) &&
  decide (0 < h) && decide (Nat.gcd (h-1) q = 1) && decide (mp q h p = 1)

theorem checkedPrime {q p t a : ℕ} (hp : p.Prime)
    (h : checkPrime q p t a = true) : q.Prime := by
  simp only [checkPrime, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hq, ht⟩, bound⟩, pos⟩, cop⟩, test⟩ := h
  exact square_range hq bound fun _ hr hd =>
    orderDivisor hq hp ht (a := a) rfl pos cop test hr hd

end Gap287.G24

namespace Gap287.Jump
open G23.CubicPrime

private theorem mp_cast {n : ℕ} (hn : 1 < n) (a d : ℕ) :
    (mp n a d : ZMod n) = (a : ZMod n)^d := by
  rw [mp_spec hn, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_mod _ _

private theorem mp_one {n : ℕ} (hn : 1 < n) (a d : ℕ) :
    mp n a d = 1 ↔ (a : ZMod n)^d = 1 := by
  rw [← mp_cast hn, ← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff]
  unfold Nat.ModEq
  rw [mp_spec hn, Nat.mod_mod, Nat.mod_eq_of_lt hn]

/-- The factors of n−1 are listed with multiplicity. -/
structure Pratt where
  n : ℕ
  a : ℕ
  factors : List ℕ

def Pratt.valid (r : Pratt) (known : List ℕ) : Bool :=
  decide (1 < r.n) && decide (r.factors.prod = r.n-1) &&
  decide (mp r.n r.a (r.n-1) = 1) &&
  r.factors.all fun p => decide (p ∈ known) && decide (mp r.n r.a ((r.n-1)/p) ≠ 1)

theorem Pratt.prime {r : Pratt} {known : List ℕ} (h : r.valid known = true)
    (hk : ∀ n ∈ known, Nat.Prime n) : r.n.Prime := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hn, he⟩, ha⟩, hall⟩ := h
  apply lucas_primality _ _ ((mp_one hn _ _).mp ha)
  intro p hp hd
  rw [← he] at hd
  obtain ⟨b,hb,hpb⟩ := hp.prime.dvd_prod_iff.mp hd
  obtain ⟨hbk,hshort⟩ := hall b hb
  rw [(Nat.prime_dvd_prime_iff_eq hp (hk _ hbk)).mp hpb]
  exact fun h => hshort ((mp_one hn _ _).mpr h)

def proves (p : ℕ) : List ℕ → List Pratt → Bool
  | known, [] => decide (p ∈ known)
  | known, r::rs => r.valid known && proves p (r.n :: known) rs

theorem proves_prime {p : ℕ} {rs : List Pratt} (h : proves p [2] rs = true) :
    p.Prime := by
  suffices aux : ∀ ks, (∀ n ∈ ks, Nat.Prime n) → proves p ks rs = true → p.Prime by
    exact aux [2] (by simp [Nat.prime_two]) h
  clear h
  induction rs with
  | nil =>
    intro ks hk hk'
    exact hk _ (of_decide_eq_true hk')
  | cons r rs ih =>
    intro ks hk hc
    obtain ⟨hr,ht⟩ := Bool.and_eq_true _ _ |>.mp hc
    exact ih _ (List.forall_mem_cons.mpr ⟨Pratt.prime hr hk,hk⟩) ht
end Gap287.Jump

namespace Gap287.G23.LocalRange
open Finset

open Real
variable {z M : ℕ}

lemma window {z m : ℕ} (hz : 0 < z) (hm : z ≤ m) :
    ∑ n ∈ Ioc z m, 1/(n:ℝ) ≤ log m - log z := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ioc_succ_top hm]
    have ha : (0:ℝ) < m := by exact_mod_cast hz.trans_le hm
    have hb : (0:ℝ) < ↑(m+1:ℕ) := by positivity
    have h := log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at h
    have he : 1/(↑(m+1:ℕ):ℝ) + ((m:ℝ)/↑(m+1:ℕ)-1) = 0 := by
      push_cast
      field_simp
      ring
    linarith

theorem harmonic (pos : 0 < z) (lo : z ≤ M) (hi : M ≤ 2718*z/1000) :
    (∑ n ∈ Ioc z M, 1 / (n : ℝ)) < 1 := by
  have zp : (0:ℝ) < z := by exact_mod_cast pos
  have mp : (0:ℝ) < M := by exact_mod_cast (pos.trans_le lo)
  apply (window pos lo).trans_lt
  rw [← log_div mp.ne' zp.ne', log_lt_iff_lt_exp (by positivity), div_lt_iff₀ zp]
  have cut : 1000*(M:ℝ) ≤ 2718*z := by
    exact_mod_cast (show 1000*M ≤ 2718*z by omega)
  linarith only [mul_lt_mul_of_pos_right exp_one_gt_d9 zp, cut, zp]
end Gap287.G23.LocalRange

namespace Gap287.G24

def U : ℕ := 5^24 * 2^16945

end Gap287.G24

namespace Gap287.Jump

/-- There is no exact reciprocal sum with first term m, last term M
and a selected denominator in every consecutive pair. -/
def SafeAt (M : ℕ) : Prop :=
  ∀ (m : ℕ) (S : Finset ℕ),
    1 < m → m ∈ S → M ∈ S → (∀ n ∈ S, m ≤ n ∧ n ≤ M) →
    (∑ n ∈ S, 1 / (n : ℝ)) = 1 →
    (∀ n, m ≤ n → n < M → n ∈ S ∨ n+1 ∈ S) → False

def Range (lo hi : ℕ) : Prop := ∀ M, lo ≤ M → M ≤ hi → SafeAt M

theorem Range.join {a b c d : ℕ} (left : Range a b) (right : Range c d)
    (link : c ≤ b+1) : Range a d := by
  intro M hM hm
  by_cases h : M ≤ b
  · exact left M hM h
  · exact right M (by omega) hm
end Gap287.Jump

/-!
A finite certificate for a prohibited site in a modular row.

The bit numbered `r` in a mask represents residue `r` modulo `p`. Start with
the compulsory term `D / a`, then consider each optional term once. A bit absent
at the end rules out every subset requiring it. Only this implication is
needed, so the proof uses a one-sided invariant.

All operations in the checker reduce in the kernel. Keeping the mask in the
form `(1 <<< p) - 1` avoids the kernel size guard on exponentiation at large
moduli. The proof may rewrite it as `2 ^ p - 1` symbolically.
-/

namespace Gap287.G27

/-- Keep the old residues and add a copy shifted cyclically by `w`, where
the checker supplies `w < p`. -/
def rowStep (p w B : ℕ) : ℕ :=
  B ||| ((B <<< w) &&& ((1 <<< p) - 1)) ||| (B >>> (p - w))

/-- Start with the compulsory site and process optional positive indices
in `[lo, k]`. The index zero contributes zero under natural division. -/
def rowMask (p D lo a : ℕ) : ℕ → ℕ
  | 0 => 1 <<< ((D / a) % p)
  | k + 1 =>
    let B := rowMask p D lo a k
    if lo ≤ k + 1 ∧ k + 1 ≠ a then
      rowStep p (D / (k + 1) % p) B
    else B

/-- Return true if no modular zero can include `a`. This is a sufficient
exclusion test. For `a` outside the interval the soundness claim is vacuous. -/
def rowExcluded (p D lo K a : ℕ) : Bool :=
  !(rowMask p D lo a K).testBit 0

private theorem rowStep_keep {p w B i : ℕ} (h : B.testBit i = true) :
    (rowStep p w B).testBit i = true := by
  simp only [rowStep, Nat.testBit_or, h, Bool.true_or]

private theorem rowStep_add {p B n w : ℕ} (hp : 0 < p)
    (h : B.testBit (n % p) = true) :
    (rowStep p (w % p) B).testBit ((n + w) % p) = true := by
  have hn := Nat.mod_lt n hp
  have hw := Nat.mod_lt w hp
  rw [Nat.add_mod]
  simp only [rowStep, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases hs : n % p + w % p < p
  · rw [Nat.mod_eq_of_lt hs]
    have hge : n % p + w % p ≥ w % p := by omega
    simp [hs, hge, h]
  · have ge : n % p + w % p ≥ p := by omega
    have lt : n % p + w % p - p < p := by omega
    rw [Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt lt]
    have heq : p - w % p + (n % p + w % p - p) = n % p := by omega
    simp [heq, h]

private theorem rowMask_contains {p D lo K a : ℕ} (hp : 0 < p)
    {J : Finset ℕ} (hJ : J ⊆ Finset.Icc lo K) (ha : a ∉ J) :
    (rowMask p D lo a K).testBit ((D / a + ∑ j ∈ J, D / j) % p) = true := by
  induction K generalizing J with
  | zero =>
    have hz : (∑ j ∈ J, D / j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj0 := (Finset.mem_Icc.mp (hJ hj)).2
      simp [Nat.eq_zero_of_le_zero hj0]
    simp [hz, rowMask, Nat.testBit_shiftLeft, Nat.testBit_zero]
  | succ k ih =>
    by_cases hk : k + 1 ∈ J
    · have hsub : J.erase (k + 1) ⊆ Finset.Icc lo k := by
        intro j hj
        obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
        obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hJ hj)
        exact Finset.mem_Icc.mpr ⟨hl, by omega⟩
      have hbit := ih hsub (fun h => ha (Finset.mem_erase.mp h).2)
      have hstep : lo ≤ k + 1 ∧ k + 1 ≠ a :=
        ⟨(Finset.mem_Icc.mp (hJ hk)).1, fun he => ha (he ▸ hk)⟩
      rw [← Finset.sum_erase_add J (fun j => D / j) hk, ← Nat.add_assoc]
      simp only [rowMask, if_pos hstep]
      exact rowStep_add hp hbit
    · have hsub : J ⊆ Finset.Icc lo k := by
        intro j hj
        obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hJ hj)
        have hne : j ≠ k + 1 := fun he => hk (he ▸ hj)
        exact Finset.mem_Icc.mpr ⟨hl, by omega⟩
      have hbit := ih hsub ha
      simp only [rowMask]
      split
      · exact rowStep_keep hbit
      · exact hbit

/-- No positive modulus can exclude a site in an actual zero-sum subset.
Primality and exact divisibility of `D` by the indices are unnecessary. -/
theorem rowExcluded_sound {p D lo K a : ℕ} (hp : 0 < p)
    {J : Finset ℕ} (hJ : J ⊆ Finset.Icc lo K) (ha : a ∈ J)
    (hd : p ∣ ∑ j ∈ J, D / j) : rowExcluded p D lo K a = false := by
  have hs : J.erase a ⊆ Finset.Icc lo K := (Finset.erase_subset a J).trans hJ
  have hbit := rowMask_contains (D := D) hp hs (Finset.notMem_erase a J)
  rw [Nat.add_comm, Finset.sum_erase_add J (fun j => D / j) ha,
    Nat.mod_eq_zero_of_dvd hd] at hbit
  simp [rowExcluded, hbit]

/-- Apply a concrete `by decide +kernel` certificate to a modular row. -/
theorem rowExcluded_notMem {p D lo K a : ℕ} (hp : 0 < p)
    (hcheck : rowExcluded p D lo K a = true)
    {J : Finset ℕ} (hJ : J ⊆ Finset.Icc lo K) (hd : p ∣ ∑ j ∈ J, D / j) :
    a ∉ J := by
  intro ha
  have hf := rowExcluded_sound hp hJ ha hd
  rw [hcheck] at hf
  contradiction

end Gap287.G27

/-!
A legal mask containing a prescribed site can require an earlier site without
specifying which one. Keep that disjunction until coverage and mass provide
the lower bound on all denominators of the same list.
-/

namespace Gap287.G27
open Finset G23 G23.RenewRow

variable {p e a b K D m M L B : ℕ} {S : Finset ℕ}

/-- Transfer the test on a restricted cofactor interval into a disjunction
on the actual selection, without a hypothesis on its least denominator. -/
theorem needsLow (one : mass S = 1) (bounds : ∀ n ∈ S, 0 < n ∧ n ≤ M)
    (hp : p.Prime) (he : 0 < e) (cap : Cap K D) (upper : M < (K+1)*p^e)
    (test : rowExcluded p D (b+1) K a = true) (hit : a*p^e ∈ S) :
    ∃ j ∈ Icc 1 b, j*p^e ∈ S := by
  let t := p^e
  have tp : 0 < t := pow_pos hp.pos _
  let A := S.filter (fun n => t ∣ n)
  let J := A.image (fun n => n/t)
  have cof (n : ℕ) (hn : n ∈ A) : n/t ∈ Icc 1 K := by
    obtain ⟨hnS,dv⟩ := mem_filter.mp hn
    obtain ⟨pos,le⟩ := bounds n hnS
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le tp).mpr (by
      rw [one_mul]; exact Nat.le_of_dvd pos dv),
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul tp).mpr (le.trans_lt upper))⟩
  have inj : Set.InjOn (fun n => n/t) ↑A := by
    intro i hi j hj eq
    change i/t = j/t at eq
    rw [← Nat.div_mul_cancel (show t ∣ i from (mem_filter.mp hi).2),
        ← Nat.div_mul_cancel (show t ∣ j from (mem_filter.mp hj).2), eq]
  have legal : p ∣ ∑ j ∈ J, D/j := by
    unfold J
    rw [sum_image inj]
    apply row_dvd one (fun n hn => (bounds n hn).1) hp he
    intro n hn dv
    obtain ⟨lo,hi⟩ := mem_Icc.mp (cof n (mem_filter.mpr ⟨hn,dv⟩))
    exact cap.clears _ lo hi
  have mem : a ∈ J := mem_image.mpr
    ⟨a*t,mem_filter.mpr ⟨hit, dvd_mul_left t a⟩,Nat.mul_div_cancel _ tp⟩
  by_contra ban
  have trimmed : J ⊆ Icc (b+1) K := by
    intro j hj
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    obtain ⟨pos,le⟩ := mem_Icc.mp (cof n hn)
    refine mem_Icc.mpr ⟨?_,le⟩
    by_contra! h
    apply ban
    refine ⟨n/t,mem_Icc.mpr ⟨pos,Nat.le_of_lt_succ h⟩,?_⟩
    have hnt : t ∣ n := (mem_filter.mp hn).2
    change n/t*t ∈ S
    rw [Nat.div_mul_cancel hnt]
    exact (mem_filter.mp hn).1
  exact rowExcluded_notMem hp.pos test trimmed legal mem

/-- Lower and upper restrictions come from the identical covering list. -/
theorem covered (one : mass S = 1) (first : 1 < m) (start : m ∈ S)
    (bounds : ∀ n ∈ S, m ≤ n ∧ n ≤ M)
    (pairs : ∀ n, m ≤ n → n < M → n ∈ S ∨ n+1 ∈ S)
    (hp : p.Prime) (he : 0 < e) (cap : Cap K D)
    (test : rowExcluded p D (b+1) K a = true)
    (hq : (a*p^e+1).Prime) (big : 4 < a*p^e+1)
    (left : 8*(b*p^e) ≤ M) (anchor : a*p^e+1 ≤ M)
    (upper : M < (K+1)*p^e) (small : 10*M ≤ 27*(a*p^e)) : False := by
  have pos : ∀ n ∈ S, 0 < n := fun n hn =>
    (Nat.zero_lt_of_lt first).trans_le (bounds n hn).1
  have span := first_above (pos m start) (bounds m start).2 bounds start pairs one
  have floor : b*p^e < m := by omega
  have inside : m ≤ a*p^e := by
    by_contra! gt
    have sub : S ⊆ Ioc (a*p^e) M := fun n hn =>
      mem_Ioc.mpr ⟨gt.trans_le (bounds n hn).1,(bounds n hn).2⟩
    have hsum := sum_le_sum_of_subset_of_nonneg
      (f := fun n : ℕ => 1/(n:ℝ)) sub (fun _ _ _ => by positivity)
    have hlt := LocalRange.harmonic (z := a*p^e) (M := M)
      (by omega) (by omega) (by omega)
    exact hlt.not_ge (one.ge.trans hsum)
  rcases pairs _ inside anchor with hit | hit
  · obtain ⟨j,hj,hsel⟩ := needsLow one (fun n hn => ⟨pos n hn,(bounds n hn).2⟩)
      hp he cap upper test hit
    exact floor.not_ge ((bounds _ hsel).1.trans
      (Nat.mul_le_mul_right _ (mem_Icc.mp hj).2))
  · have absentQ := absent (e := 1) (K := 2) one pos hq (by decide)
      (fun n hn => by
        have h := (bounds n hn).2
        rw [pow_one]
        omega)
      (by simpa using big)
    exact absentQ _ hit (by rw [pow_one])

theorem band (hp : p.Prime) (he : 0 < e) (cap : Cap K D)
    (test : rowExcluded p D (b+1) K a = true)
    (hq : (a*p^e+1).Prime) (big : 4 < a*p^e+1)
    (left : 8*(b*p^e) ≤ L) (anchor : a*p^e+1 ≤ L)
    (upper : B < (K+1)*p^e) (small : 10*B ≤ 27*(a*p^e)) :
    Jump.Range L B := by

  intro M lo hi m S first start _ bounds one pairs
  exact covered one first start bounds pairs hp he cap test hq big
    (left.trans lo) (anchor.trans lo) (hi.trans_lt upper)
    ((Nat.mul_le_mul_left _ hi).trans small)

end Gap287.G27

/-! Every step starts at the successor of the previous upper bound. -/
namespace Gap287.G27
open G23
set_option maxHeartbeats 0
set_option maxRecDepth 160000
set_option exponentiation.threshold 100000

def end1 : ℕ := 31 * 6632231^750 - 1

theorem link1 : Jump.Range (G24.U+1) end1 := by
  have hp : Nat.Prime 6632231 :=
    Jump.proves_prime (rs := [⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨3,2,[2]⟩,⟨13,2,[2,2,3]⟩,⟨157,5,[2,2,3,13]⟩,⟨15073,5,[2,2,2,2,2,3,157]⟩,⟨60293,2,[2,2,15073]⟩,⟨6632231,7,[2,5,11,60293]⟩]) (by decide +kernel)
  exact band (p := 6632231) (e := 750) (a := 16) (b := 3) (K := 30) (D := 2329089562800)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 750) (a := 2^16) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end2 : ℕ := 33 * 19888301^701 - 1

theorem link2 : Jump.Range (end1+1) end2 := by
  have hp : Nat.Prime 19888301 :=
    Jump.proves_prime (rs := [⟨5,2,[2,2]⟩,⟨17,3,[2,2,2,2]⟩,⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨43,3,[2,3,7]⟩,⟨5849,3,[2,2,2,17,43]⟩,⟨11699,2,[2,5849]⟩,⟨19888301,3,[2,2,5,5,17,11699]⟩]) (by decide +kernel)
  exact band (p := 19888301) (e := 701) (a := 26) (b := 3) (K := 32) (D := 144403552893600)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 701) (a := 2^26) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end3 : ℕ := 33 * 26651587^689 - 1

theorem link3 : Jump.Range (end2+1) end3 := by
  have hp : Nat.Prime 26651587 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨13,2,[2,2,3]⟩,⟨7,3,[2,3]⟩,⟨5,2,[2,2]⟩,⟨61,2,[2,2,3,5]⟩,⟨6101,2,[2,2,5,5,61]⟩,⟨12203,2,[2,6101]⟩,⟨170843,2,[2,7,12203]⟩,⟨341687,5,[2,170843]⟩,⟨26651587,2,[2,3,13,341687]⟩]) (by decide +kernel)
  exact band (p := 26651587) (e := 689) (a := 18) (b := 4) (K := 32) (D := 144403552893600)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 689) (a := 2^18) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end4 : ℕ := 33 * 37038347^676 - 1

theorem link4 : Jump.Range (end3+1) end4 := by
  have hp : Nat.Prime 37038347 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨61,2,[2,2,3,5]⟩,⟨17,3,[2,2,2,2]⟩,⟨137,3,[2,2,2,17]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨277,5,[2,2,3,23]⟩,⟨303593,3,[2,2,2,137,277]⟩,⟨37038347,2,[2,61,303593]⟩]) (by decide +kernel)
  exact band (p := 37038347) (e := 676) (a := 18) (b := 1) (K := 32) (D := 144403552893600)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 676) (a := 2^18) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end5 : ℕ := 31 * 5397811^760 - 1

theorem link5 : Jump.Range (end4+1) end5 := by
  have hp : Nat.Prime 5397811 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨7,3,[2,3]⟩,⟨13,2,[2,2,3]⟩,⟨53,2,[2,2,13]⟩,⟨743,5,[2,7,53]⟩,⟨1487,5,[2,743]⟩,⟨5397811,2,[2,3,5,11,11,1487]⟩]) (by decide +kernel)
  exact band (p := 5397811) (e := 760) (a := 12) (b := 3) (K := 30) (D := 2329089562800)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 760) (a := 2^12) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end6 : ℕ := 34 * 37045339^676 - 1

theorem link6 : Jump.Range (end5+1) end6 := by
  have hp : Nat.Prime 37045339 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨19,2,[2,3,3]⟩,⟨571,3,[2,3,5,19]⟩,⟨7,3,[2,3]⟩,⟨491,2,[2,5,7,7]⟩,⟨983,5,[2,491]⟩,⟨37045339,2,[2,3,11,571,983]⟩]) (by decide +kernel)
  exact band (p := 37045339) (e := 676) (a := 30) (b := 4) (K := 33) (D := 144403552893600)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 676) (a := 2^30) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end7 : ℕ := 34 * 42184627^671 - 1

theorem link7 : Jump.Range (end6+1) end7 := by
  have hp : Nat.Prime 42184627 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨331,3,[2,3,5,11]⟩,⟨193,5,[2,2,2,2,2,2,3]⟩,⟨1931,2,[2,5,193]⟩,⟨42184627,2,[2,3,11,331,1931]⟩]) (by decide +kernel)
  exact band (p := 42184627) (e := 671) (a := 16) (b := 4) (K := 33) (D := 144403552893600)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 671) (a := 2^16) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end8 : ℕ := 30 * 19903229^701 - 1

theorem link8 : Jump.Range (end7+1) end8 := by
  have hp : Nat.Prime 19903229 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨7,3,[2,3]⟩,⟨89,3,[2,2,2,11]⟩,⟨179,2,[2,89]⟩,⟨359,7,[2,179]⟩,⟨75391,3,[2,3,5,7,359]⟩,⟨4975807,3,[2,3,11,75391]⟩,⟨19903229,2,[2,2,4975807]⟩]) (by decide +kernel)
  exact band (p := 19903229) (e := 701) (a := 14) (b := 3) (K := 29) (D := 2329089562800)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 701) (a := 2^14) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end9 : ℕ := 33 * 24165083^693 - 1

theorem link9 : Jump.Range (end8+1) end9 := by
  have hp : Nat.Prime 24165083 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨109,6,[2,2,3,3,3]⟩,⟨433,5,[2,2,2,2,3,3,3]⟩,⟨110849,3,[2,2,2,2,2,2,2,2,433]⟩,⟨24165083,2,[2,109,110849]⟩]) (by decide +kernel)
  exact band (p := 24165083) (e := 693) (a := 26) (b := 3) (K := 32) (D := 144403552893600)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 693) (a := 2^26) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end10 : ℕ := 31 * 8210749^740 - 1

theorem link10 : Jump.Range (end9+1) end10 := by
  have hp : Nat.Prime 8210749 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨13,2,[2,2,3]⟩,⟨73,5,[2,2,2,3,3]⟩,⟨17,3,[2,2,2,2]⟩,⟨103,5,[2,3,17]⟩,⟨8210749,2,[2,2,3,7,13,73,103]⟩]) (by decide +kernel)
  exact band (p := 8210749) (e := 740) (a := 22) (b := 3) (K := 30) (D := 2329089562800)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 740) (a := 2^22) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end11 : ℕ := 32 * 46896737^667 - 1

theorem link11 : Jump.Range (end10+1) end11 := by
  have hp : Nat.Prime 46896737 :=
    Jump.proves_prime (rs := [⟨5,2,[2,2]⟩,⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨109,6,[2,2,3,3,3]⟩,⟨2617,5,[2,2,2,3,109]⟩,⟨732761,3,[2,2,2,5,7,2617]⟩,⟨1465523,2,[2,732761]⟩,⟨46896737,3,[2,2,2,2,2,1465523]⟩]) (by decide +kernel)
  exact band (p := 46896737) (e := 667) (a := 14) (b := 2) (K := 31) (D := 72201776446800)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 667) (a := 2^14) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end12 : ℕ := 32 * 19439701^702 - 1

theorem link12 : Jump.Range (end11+1) end12 := by
  have hp : Nat.Prime 19439701 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨7,3,[2,3]⟩,⟨13,2,[2,2,3]⟩,⟨11,2,[2,5]⟩,⟨89,3,[2,2,2,11]⟩,⟨9257,3,[2,2,2,13,89]⟩,⟨19439701,14,[2,2,3,5,5,7,9257]⟩]) (by decide +kernel)
  exact band (p := 19439701) (e := 702) (a := 22) (b := 3) (K := 31) (D := 72201776446800)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 702) (a := 2^22) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end13 : ℕ := 33 * 34321909^679 - 1

theorem link13 : Jump.Range (end12+1) end13 := by
  have hp : Nat.Prime 34321909 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨601,7,[2,2,2,3,5,5]⟩,⟨13,2,[2,2,3]⟩,⟨61,2,[2,2,3,5]⟩,⟨4759,3,[2,3,13,61]⟩,⟨34321909,2,[2,2,3,601,4759]⟩]) (by decide +kernel)
  exact band (p := 34321909) (e := 679) (a := 24) (b := 4) (K := 32) (D := 144403552893600)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 679) (a := 2^24) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end14 : ℕ := 24 * 164413^981 - 1

theorem link14 : Jump.Range (end13+1) end14 := by
  have hp : Nat.Prime 164413 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨19,2,[2,3,3]⟩,⟨761,6,[2,2,2,5,19]⟩,⟨4567,3,[2,3,761]⟩,⟨164413,2,[2,2,3,3,4567]⟩]) (by decide +kernel)
  exact band (p := 164413) (e := 981) (a := 16) (b := 2) (K := 23) (D := 5354228880)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 981) (a := 2^16) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end15 : ℕ := 25 * 164413^981 - 1

theorem link15 : Jump.Range (end14+1) end15 := by
  have hp : Nat.Prime 164413 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨19,2,[2,3,3]⟩,⟨761,6,[2,2,2,5,19]⟩,⟨4567,3,[2,3,761]⟩,⟨164413,2,[2,2,3,3,4567]⟩]) (by decide +kernel)
  exact band (p := 164413) (e := 981) (a := 16) (b := 3) (K := 24) (D := 5354228880)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 981) (a := 2^16) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end16 : ℕ := 33 * 18985711^703 - 1

theorem link16 : Jump.Range (end15+1) end16 := by
  have hp : Nat.Prime 18985711 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨7,3,[2,3]⟩,⟨11,2,[2,5]⟩,⟨67,2,[2,3,11]⟩,⟨269,2,[2,2,67]⟩,⟨3767,5,[2,7,269]⟩,⟨632857,5,[2,2,2,3,7,3767]⟩,⟨18985711,3,[2,3,5,632857]⟩]) (by decide +kernel)
  exact band (p := 18985711) (e := 703) (a := 28) (b := 3) (K := 32) (D := 144403552893600)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 703) (a := 2^28) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end17 : ℕ := 34 * 48172471^666 - 1

theorem link17 : Jump.Range (end16+1) end17 := by
  have hp : Nat.Prime 48172471 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨7,3,[2,3]⟩,⟨43,3,[2,3,7]⟩,⟨13,2,[2,2,3]⟩,⟨53,2,[2,2,13]⟩,⟨107,2,[2,53]⟩,⟨29,2,[2,2,7]⟩,⟨349,2,[2,2,3,29]⟩,⟨48172471,3,[2,3,5,43,107,349]⟩]) (by decide +kernel)
  exact band (p := 48172471) (e := 666) (a := 30) (b := 4) (K := 33) (D := 144403552893600)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 666) (a := 2^30) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end18 : ℕ := 33 * 26693071^689 - 1

theorem link18 : Jump.Range (end17+1) end18 := by
  have hp : Nat.Prime 26693071 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨7,3,[2,3]⟩,⟨337,10,[2,2,2,2,3,7]⟩,⟨10111,12,[2,3,5,337]⟩,⟨889769,3,[2,2,2,11,10111]⟩,⟨26693071,3,[2,3,5,889769]⟩]) (by decide +kernel)
  exact band (p := 26693071) (e := 689) (a := 18) (b := 3) (K := 32) (D := 144403552893600)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 689) (a := 2^18) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end19 : ℕ := 32 * 16099483^710 - 1

theorem link19 : Jump.Range (end18+1) end19 := by
  have hp : Nat.Prime 16099483 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨5,2,[2,2]⟩,⟨37,2,[2,2,3,3]⟩,⟨383321,3,[2,2,2,5,7,37,37]⟩,⟨16099483,2,[2,3,7,383321]⟩]) (by decide +kernel)
  exact band (p := 16099483) (e := 710) (a := 18) (b := 3) (K := 31) (D := 72201776446800)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 710) (a := 2^18) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end20 : ℕ := 25 * 385657^916 - 1

theorem link20 : Jump.Range (end19+1) end20 := by
  have hp : Nat.Prime 385657 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨13,2,[2,2,3]⟩,⟨17,3,[2,2,2,2]⟩,⟨103,5,[2,3,17]⟩,⟨16069,2,[2,2,3,13,103]⟩,⟨385657,5,[2,2,2,3,16069]⟩]) (by decide +kernel)
  exact band (p := 385657) (e := 916) (a := 22) (b := 3) (K := 24) (D := 5354228880)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 916) (a := 2^22) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end21 : ℕ := 33 * 53628703^662 - 1

theorem link21 : Jump.Range (end20+1) end21 := by
  have hp : Nat.Prime 53628703 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨139,2,[2,3,23]⟩,⟨7,3,[2,3]⟩,⟨17,3,[2,2,2,2]⟩,⟨1531,2,[2,3,3,5,17]⟩,⟨64303,6,[2,3,7,1531]⟩,⟨53628703,3,[2,3,139,64303]⟩]) (by decide +kernel)
  exact band (p := 53628703) (e := 662) (a := 22) (b := 3) (K := 32) (D := 144403552893600)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 662) (a := 2^22) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end22 : ℕ := 25 * 296981^935 - 1

theorem link22 : Jump.Range (end21+1) end22 := by
  have hp : Nat.Prime 296981 :=
    Jump.proves_prime (rs := [⟨5,2,[2,2]⟩,⟨3,2,[2]⟩,⟨31,3,[2,3,5]⟩,⟨7,3,[2,3]⟩,⟨17,3,[2,2,2,2]⟩,⟨239,7,[2,7,17]⟩,⟨479,13,[2,239]⟩,⟨296981,2,[2,2,5,31,479]⟩]) (by decide +kernel)
  exact band (p := 296981) (e := 935) (a := 20) (b := 2) (K := 24) (D := 5354228880)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 935) (a := 2^20) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end23 : ℕ := 26 * 296981^935 - 1

theorem link23 : Jump.Range (end22+1) end23 := by
  have hp : Nat.Prime 296981 :=
    Jump.proves_prime (rs := [⟨5,2,[2,2]⟩,⟨3,2,[2]⟩,⟨31,3,[2,3,5]⟩,⟨7,3,[2,3]⟩,⟨17,3,[2,2,2,2]⟩,⟨239,7,[2,7,17]⟩,⟨479,13,[2,239]⟩,⟨296981,2,[2,2,5,31,479]⟩]) (by decide +kernel)
  exact band (p := 296981) (e := 935) (a := 20) (b := 3) (K := 25) (D := 26771144400)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 935) (a := 2^20) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end24 : ℕ := 33 * 32645177^681 - 1

theorem link24 : Jump.Range (end23+1) end24 := by
  have hp : Nat.Prime 32645177 :=
    Jump.proves_prime (rs := [⟨17,3,[2,2,2,2]⟩,⟨257,3,[2,2,2,2,2,2,2,2]⟩,⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨29,2,[2,2,7]⟩,⟨233,3,[2,2,2,29]⟩,⟨467,2,[2,233]⟩,⟨4080647,5,[2,17,257,467]⟩,⟨32645177,3,[2,2,2,4080647]⟩]) (by decide +kernel)
  exact band (p := 32645177) (e := 681) (a := 14) (b := 4) (K := 32) (D := 144403552893600)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 681) (a := 2^14) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end25 : ℕ := 31 * 5631889^758 - 1

theorem link25 : Jump.Range (end24+1) end25 := by
  have hp : Nat.Prime 5631889 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨17,3,[2,2,2,2]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨3911,13,[2,5,17,23]⟩,⟨117331,3,[2,3,5,3911]⟩,⟨5631889,11,[2,2,2,2,3,117331]⟩]) (by decide +kernel)
  exact band (p := 5631889) (e := 758) (a := 12) (b := 3) (K := 30) (D := 2329089562800)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 758) (a := 2^12) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end26 : ℕ := 29 * 1739021^820 - 1

theorem link26 : Jump.Range (end25+1) end26 := by
  have hp : Nat.Prime 1739021 :=
    Jump.proves_prime (rs := [⟨5,2,[2,2]⟩,⟨3,2,[2]⟩,⟨37,2,[2,2,3,3]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨47,5,[2,23]⟩,⟨86951,7,[2,5,5,37,47]⟩,⟨1739021,2,[2,2,5,86951]⟩]) (by decide +kernel)
  exact band (p := 1739021) (e := 820) (a := 16) (b := 3) (K := 28) (D := 80313433200)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 820) (a := 2^16) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end27 : ℕ := 33 * 61436839^657 - 1

theorem link27 : Jump.Range (end26+1) end27 := by
  have hp : Nat.Prime 61436839 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨13,2,[2,2,3]⟩,⟨53,2,[2,2,13]⟩,⟨107,2,[2,53]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨5981,3,[2,2,5,13,23]⟩,⟨10239473,3,[2,2,2,2,107,5981]⟩,⟨61436839,3,[2,3,10239473]⟩]) (by decide +kernel)
  exact band (p := 61436839) (e := 657) (a := 28) (b := 2) (K := 32) (D := 144403552893600)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 657) (a := 2^28) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end28 : ℕ := 29 * 2115653^809 - 1

theorem link28 : Jump.Range (end27+1) end28 := by
  have hp : Nat.Prime 2115653 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨17,3,[2,2,2,2]⟩,⟨101,2,[2,2,5,5]⟩,⟨6869,2,[2,2,17,101]⟩,⟨2115653,2,[2,2,7,11,6869]⟩]) (by decide +kernel)
  exact band (p := 2115653) (e := 809) (a := 12) (b := 2) (K := 28) (D := 80313433200)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 809) (a := 2^12) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end29 : ℕ := 34 * 56671177^660 - 1

theorem link29 : Jump.Range (end28+1) end29 := by
  have hp : Nat.Prime 56671177 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨13,2,[2,2,3]⟩,⟨131,2,[2,5,13]⟩,⟨1049,3,[2,2,2,131]⟩,⟨2251,7,[2,3,3,5,5,5]⟩,⟨56671177,5,[2,2,2,3,1049,2251]⟩]) (by decide +kernel)
  exact band (p := 56671177) (e := 660) (a := 18) (b := 4) (K := 33) (D := 144403552893600)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 660) (a := 2^18) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end30 : ℕ := 32 * 48270349^666 - 1

theorem link30 : Jump.Range (end29+1) end30 := by
  have hp : Nat.Prime 48270349 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨5,2,[2,2]⟩,⟨31,3,[2,3,5]⟩,⟨37,2,[2,2,3,3]⟩,⟨41,6,[2,2,2,5]⟩,⟨83,2,[2,41]⟩,⟨167,5,[2,83]⟩,⟨48270349,6,[2,2,3,3,7,31,37,167]⟩]) (by decide +kernel)
  exact band (p := 48270349) (e := 666) (a := 16) (b := 3) (K := 31) (D := 72201776446800)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 666) (a := 2^16) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end31 : ℕ := 32 * 12519811^721 - 1

theorem link31 : Jump.Range (end30+1) end31 := by
  have hp : Nat.Prime 12519811 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨41,6,[2,2,2,5]⟩,⟨83,2,[2,41]⟩,⟨11,2,[2,5]⟩,⟨19,2,[2,3,3]⟩,⟨419,2,[2,11,19]⟩,⟨139109,2,[2,2,83,419]⟩,⟨12519811,3,[2,3,3,5,139109]⟩]) (by decide +kernel)
  exact band (p := 12519811) (e := 721) (a := 22) (b := 3) (K := 31) (D := 72201776446800)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 721) (a := 2^22) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end32 : ℕ := 27 * 653617^880 - 1

theorem link32 : Jump.Range (end31+1) end32 := by
  have hp : Nat.Prime 653617 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨17,3,[2,2,2,2]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨89,3,[2,2,2,11]⟩,⟨653617,7,[2,2,2,2,3,3,3,17,89]⟩]) (by decide +kernel)
  exact band (p := 653617) (e := 880) (a := 18) (b := 3) (K := 26) (D := 26771144400)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 880) (a := 2^18) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end33 : ℕ := 33 * 16903637^708 - 1

theorem link33 : Jump.Range (end32+1) end33 := by
  have hp : Nat.Prime 16903637 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨29,2,[2,2,7]⟩,⟨5,2,[2,2]⟩,⟨101,2,[2,2,5,5]⟩,⟨607,3,[2,3,101]⟩,⟨3643,2,[2,3,607]⟩,⟨145721,3,[2,2,2,5,3643]⟩,⟨16903637,2,[2,2,29,145721]⟩]) (by decide +kernel)
  exact band (p := 16903637) (e := 708) (a := 16) (b := 2) (K := 32) (D := 144403552893600)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 708) (a := 2^16) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end34 : ℕ := 31 * 4795079^766 - 1

theorem link34 : Jump.Range (end33+1) end34 := by
  have hp : Nat.Prime 4795079 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨73,5,[2,2,2,3,3]⟩,⟨5,2,[2,2]⟩,⟨41,6,[2,2,2,5]⟩,⟨821,2,[2,2,5,41]⟩,⟨16421,2,[2,2,5,821]⟩,⟨32843,2,[2,16421]⟩,⟨4795079,7,[2,73,32843]⟩]) (by decide +kernel)
  exact band (p := 4795079) (e := 766) (a := 16) (b := 3) (K := 30) (D := 2329089562800)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 766) (a := 2^16) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end35 : ℕ := 33 * 19491049^702 - 1

theorem link35 : Jump.Range (end34+1) end35 := by
  have hp : Nat.Prime 19491049 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨17,3,[2,2,2,2]⟩,⟨13,2,[2,2,3]⟩,⟨1327,3,[2,3,13,17]⟩,⟨270709,2,[2,2,3,17,1327]⟩,⟨19491049,11,[2,2,2,3,3,270709]⟩]) (by decide +kernel)
  exact band (p := 19491049) (e := 702) (a := 22) (b := 4) (K := 32) (D := 144403552893600)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 702) (a := 2^22) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end36 : ℕ := 34 * 38144017^675 - 1

theorem link36 : Jump.Range (end35+1) end36 := by
  have hp : Nat.Prime 38144017 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨13,2,[2,2,3]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨47,5,[2,23]⟩,⟨283,3,[2,3,47]⟩,⟨264889,17,[2,2,2,3,3,13,283]⟩,⟨38144017,5,[2,2,2,2,3,3,264889]⟩]) (by decide +kernel)
  exact band (p := 38144017) (e := 675) (a := 16) (b := 4) (K := 33) (D := 144403552893600)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 675) (a := 2^16) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end37 : ℕ := 33 * 20948419^699 - 1

theorem link37 : Jump.Range (end36+1) end37 := by
  have hp : Nat.Prime 20948419 :=
    Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨881,3,[2,2,2,2,5,11]⟩,⟨1321,13,[2,2,2,3,5,11]⟩,⟨20948419,2,[2,3,3,881,1321]⟩]) (by decide +kernel)
  exact band (p := 20948419) (e := 699) (a := 24) (b := 4) (K := 32) (D := 144403552893600)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 699) (a := 2^24) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def end38 : ℕ := 29 * 1066001^849 - 1

theorem link38 : Jump.Range (end37+1) end38 := by
  have hp : Nat.Prime 1066001 :=
    Jump.proves_prime (rs := [⟨5,2,[2,2]⟩,⟨3,2,[2]⟩,⟨13,2,[2,2,3]⟩,⟨41,6,[2,2,2,5]⟩,⟨1066001,3,[2,2,2,2,5,5,5,13,41]⟩]) (by decide +kernel)
  exact band (p := 1066001) (e := 849) (a := 26) (b := 3) (K := 28) (D := 80313433200)
    hp (by decide) ⟨by decide +kernel,RenewRow.check_sound (by decide +kernel)⟩
    (by decide +kernel)
    (G24.checkedPrime (t := 849) (a := 2^26) hp (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def reached : ℕ := end38

theorem extension : Jump.Range (G24.U+1) reached :=
  (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join (Jump.Range.join link1 link2 le_rfl) link3 le_rfl) link4 le_rfl) link5 le_rfl) link6 le_rfl) link7 le_rfl) link8 le_rfl) link9 le_rfl) link10 le_rfl) link11 le_rfl) link12 le_rfl) link13 le_rfl) link14 le_rfl) link15 le_rfl) link16 le_rfl) link17 le_rfl) link18 le_rfl) link19 le_rfl) link20 le_rfl) link21 le_rfl) link22 le_rfl) link23 le_rfl) link24 le_rfl) link25 le_rfl) link26 le_rfl) link27 le_rfl) link28 le_rfl) link29 le_rfl) link30 le_rfl) link31 le_rfl) link32 le_rfl) link33 le_rfl) link34 le_rfl) link35 le_rfl) link36 le_rfl) link37 le_rfl) link38 le_rfl)

end Gap287.G27

namespace Gap287.G27
open Finset

set_option exponentiation.threshold 100000
set_option maxRecDepth 160000

/-- The interval is nonempty. Its upper endpoint is given explicitly. -/
theorem endpoints : 5^24 * 2^16945 < reached ∧ reached = 29 * 1066001^849 - 1 := by decide +kernel

/-- An exact reciprocal sum in this band must miss two neighbouring sites. -/
theorem missing {m M : ℕ} {S : Finset ℕ} (lo : 5^24 * 2^16945 < M) (hi : M ≤ 29 * 1066001^849 - 1)
    (first : 1 < m) (start : m ∈ S) (last : M ∈ S)
    (bounds : ∀ n ∈ S, m ≤ n ∧ n ≤ M)
    (one : (∑ n ∈ S, 1 / (n : ℝ)) = 1) :
    ∃ x, m ≤ x ∧ x < M ∧ x ∉ S ∧ x + 1 ∉ S := by
  by_contra h
  apply extension M lo hi m S first start last bounds one
  intro n hn hn'
  by_cases hit : n ∈ S
  · exact .inl hit
  · exact .inr (by_contra fun h' => h ⟨n, hn, hn', hit, h'⟩)

/-- Consecutive members of the selected set differ by at least three. -/
theorem gap {M : ℕ} {S : Finset ℕ} (lo : 5^24 * 2^16945 < M) (hi : M ≤ 29 * 1066001^849 - 1)
    (sub : S ⊆ Icc 2 M) (last : M ∈ S)
    (one : (∑ n ∈ S, 1 / (n : ℝ)) = 1) :
    ∃ a ∈ S, ∃ b ∈ S, a + 3 ≤ b ∧ ∀ n ∈ S, n ≤ a ∨ b ≤ n := by
  have ne : S.Nonempty := ⟨M, last⟩
  let m := S.min' ne
  have start : m ∈ S := S.min'_mem ne
  have bounds : ∀ n ∈ S, m ≤ n ∧ n ≤ M :=
    fun n hn => ⟨S.min'_le n hn, (mem_Icc.mp (sub hn)).2⟩
  obtain ⟨x, hx, hxM, nox, nox'⟩ :=
    missing lo hi (mem_Icc.mp (sub start)).1 start last bounds one
  let left := S.filter (fun n => n ≤ x)
  let right := S.filter (fun n => x < n)
  have hl : left.Nonempty := ⟨m, mem_filter.mpr ⟨start, hx⟩⟩
  have hr : right.Nonempty := ⟨M, mem_filter.mpr ⟨last, hxM⟩⟩
  obtain ⟨ha, ax⟩ := mem_filter.mp (left.max'_mem hl)
  obtain ⟨hb, xb⟩ := mem_filter.mp (right.min'_mem hr)
  have al : left.max' hl < x := lt_of_le_of_ne ax (fun h => nox (h ▸ ha))
  have br : x + 1 < right.min' hr := lt_of_le_of_ne (Nat.succ_le_of_lt xb)
    (fun h => nox' (h.symm ▸ hb))
  refine ⟨_, ha, _, hb, by omega, ?_⟩
  intro n hn
  rcases le_or_gt n x with h | h
  · exact .inl (left.le_max' n (mem_filter.mpr ⟨hn, h⟩))
  · exact .inr (right.min'_le n (mem_filter.mpr ⟨hn, h⟩))

/-- The two indices in the increasing list are adjacent. -/
theorem orderedGap {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (mono : StrictMono s) (first : 1 < s ⟨0, by omega⟩)
    (one : (∑ i, 1 / (s i : ℝ)) = 1)
    (lo : 5^24 * 2^16945 < s ⟨k-1, by omega⟩) (hi : s ⟨k-1, by omega⟩ ≤ 29 * 1066001^849 - 1) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ s i + 3 ≤ s j := by
  let F := univ.image s
  have mem (i : Fin k) : s i ∈ F := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have sub : F ⊆ Icc 2 (s ⟨k-1, by omega⟩) := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    refine mem_Icc.mpr ⟨first.trans_le (mono.monotone (Fin.le_def.mpr (Nat.zero_le _))), ?_⟩
    exact mono.monotone (Fin.le_def.mpr (show i.val ≤ k - 1 by omega))
  have mass : (∑ n ∈ F, 1 / (n : ℝ)) = 1 := by
    unfold F
    rw [sum_image mono.injective.injOn]
    exact one
  obtain ⟨a, ha, b, hb, jump, split⟩ := gap lo hi sub (mem _) mass
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := mem_image.mp hb
  have ij : i.val < j.val := Fin.lt_def.mp (mono.lt_iff_lt.mp (by omega))
  refine ⟨i, j, ?_, jump⟩
  by_contra h
  let t : Fin k := ⟨i.val + 1, by omega⟩
  have it : i < t := Fin.lt_def.mpr (Nat.lt_succ_self _)
  have tj : t < j := Fin.lt_def.mpr (show i.val + 1 < j.val by omega)
  exact (split _ (mem t)).elim (mono it).not_ge (mono tj).not_ge

#print axioms extension
#print axioms endpoints
#print axioms missing
#print axioms gap
#print axioms orderedGap
end Gap287.G27
