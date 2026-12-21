import OMAReductions.R_Erdos287_erdos_287_R3

-- Step Erdos287.erdos_287.R3.H2
-- Credit: @joewandy
/-!
Given a counterexample, every adjacent pair in the top half meets the
list. A selected multiple forces a divisibility relation by clearing
its cofactors. This adapts the prime-power exclusion argument of Xuyang
Peng (Denominator gaps in Egyptian fractions, Hexagon 2612.00039v1).
The bounds on the span then put each such multiple among the exceptions.
Hence neither count can have a strict surplus.
-/

/- An elementary power-of-a-prime version of Peng's exclusion lemma.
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

/- Necessary bounds on the first denominator of a hypothetical counterexample. -/
open Real Finset
namespace Gap287

/-- The first chosen term is no larger than half the last one. -/
theorem first_le_half {A : Finset ℕ} {m M : ℕ} (hpos : 0 < m) (hlt : m < M)
    (hrange : ∀ n ∈ A, m ≤ n ∧ n ≤ M) (hM : M ∈ A)
    (h1 : ∑ n ∈ A, 1/(n:ℝ) = 1) : m ≤ M / 2 := by
  have hpos' : 0 < (m:ℝ) := by exact_mod_cast hpos
  have hstrict : ∑ n ∈ A, 1/(n:ℝ) < ∑ _n ∈ A, 1/(m:ℝ) := by
    refine sum_lt_sum (fun n hn => one_div_le_one_div_of_le hpos' ?_) ⟨M,hM,?_⟩
    · exact_mod_cast (hrange n hn).1
    · exact one_div_lt_one_div_of_lt hpos' (by exact_mod_cast hlt)
  rw [h1, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, one_lt_div hpos'] at hstrict
  have hcard : m < A.card := by exact_mod_cast hstrict
  have ht : A.card ≤ M+1-m := Nat.card_Icc m M ▸
    card_le_card (show A ⊆ Icc m M from fun n hn => mem_Icc.mpr (hrange n hn))
  omega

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

/-
Two sufficient counting tests at a specified maximum. These test ordinary
integers and reciprocal sums. They do not quantify over putative solutions.
The analytic estimates for the counts are separate from this implication.
-/

open Finset
namespace Gap287
noncomputable section
open scoped Classical

/-- The numerator test for the proportional cofactor interval.
It works for every common denominator, including a multiple of the lcm. -/
def Exceptional (M q : ℕ) : Prop :=
  ∃ J : Finset ℕ, J.Nonempty ∧
    (∀ j ∈ J, 13533*(M/q) < 100000*j ∧ j ≤ M/q) ∧
    ∀ D : ℕ, (∀ j ∈ J, j ∣ D) → q ∣ ∑ j ∈ J, D / j

theorem exceptional_of_mem {A : Finset ℕ} {M q : ℕ} (hq : q.Prime)
    (hs : mass A = 1) (hrange : ∀ n ∈ A, 13533*M < 100000*n ∧ n ≤ M)
    {n : ℕ} (hn : n ∈ A) (hd : q ∣ n) : Exceptional M q := by
  let S := A.filter fun t => q ∣ t
  let J := S.image fun t => t/q
  have hpos : ∀ t ∈ A, 0 < t := fun t ht => by have := hrange t ht; omega
  refine ⟨J,⟨n/q, mem_image_of_mem _ (mem_filter.mpr ⟨hn,hd⟩)⟩,?_,?_⟩
  · intro j hj
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    obtain ⟨ht,hqt⟩ := mem_filter.mp ht
    obtain ⟨hlo,hhi⟩ := hrange t ht
    refine ⟨Nat.lt_of_mul_lt_mul_right (a := q) ?_, Nat.div_le_div_right hhi⟩
    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.div_mul_cancel hqt]
    exact (Nat.mul_le_mul_left 13533 (show M/q*q ≤ M by rw [mul_comm]; exact Nat.mul_div_le M q)).trans_lt hlo
  · intro D hD
    have inj : Set.InjOn (fun t => t/q) ↑S := by
      intro a ha b hb hab
      change a/q = b/q at hab
      rw [← Nat.div_mul_cancel (show q ∣ a from (mem_filter.mp ha).2),
        ← Nat.div_mul_cancel (show q ∣ b from (mem_filter.mp hb).2),hab]
    unfold J
    rw [sum_image inj]
    have hdiv : ∀ t ∈ A, q^1 ∣ t → t / q^1 ∣ D := by
      rw [pow_one]
      exact fun t ht hd => hD _ (mem_image_of_mem _ (mem_filter.mpr ⟨ht,hd⟩))
    simpa only [pow_one] using row_dvd hs hpos hq (by decide : 0 < 1) hdiv

def Large (M K n : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ M < q*(K+1)

def Possible (M K n : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ M < q*(K+1) ∧ Exceptional M q

/-- Adjacent starts in the top half with two sufficiently large factors. -/
def starts (M K : ℕ) : Finset ℕ :=
  (Ico (M/2+1) M).filter (fun n => Large M K n ∧ Large M K (n+1))

def escapes (M K : ℕ) : Finset ℕ :=
  (starts M K).filter (fun n => Possible M K n ∨ Possible M K (n+1))

/-- The alternative test, counting predecessors of primes. -/
def predecessors (M K : ℕ) : Finset ℕ :=
  (Ico (M/2+1) M).filter (fun n => Large M K n ∧ (n+1).Prime)

def escapedPredecessors (M K : ℕ) : Finset ℕ :=
  (predecessors M K).filter (fun n => Possible M K n)

/-- Enough survivors in either count would force the required gap.
One may choose a different test and a different K at each M. -/
def Enough (M : ℕ) : Prop :=
  ∃ K : ℕ, (escapes M K).card < (starts M K).card ∨
    (escapedPredecessors M K).card < (predecessors M K).card

/-- No representation of this maximum with gaps at most two can pass
either purely arithmetical test. -/
theorem fails_tests {A : Finset ℕ} {m M : ℕ}
    (hpos : 0 < m) (hlt : m < M) (hrange : ∀ n ∈ A, m ≤ n ∧ n ≤ M)
    (hm : m ∈ A) (hM : M ∈ A)
    (hpairs : ∀ n, m ≤ n → n < M → n ∈ A ∨ n+1 ∈ A)
    (hs : mass A = 1) : ¬ Enough M := by
  have upper := first_le_half hpos hlt hrange hM hs
  have lower := first_above hpos hlt.le hrange hm hpairs hs
  have hr (n : ℕ) (hn : n ∈ A) : 13533*M < 100000*n ∧ n ≤ M := by
    obtain ⟨lo,hi⟩ := hrange n hn
    omega
  rintro ⟨K,h⟩
  have pay (n : ℕ) (hn : n ∈ A) (hf : Large M K n) : Possible M K n := by
    obtain ⟨q,hq,hd,hb⟩ := hf
    exact ⟨q,hq,hd,hb,exceptional_of_mem hq hs hr hn hd⟩
  rcases h with left|right
  · apply left.not_ge
    apply card_le_card
    intro n hn
    obtain ⟨hh,hf,hg⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hh
    refine mem_filter.mpr ⟨hn,?_⟩
    exact (hpairs n (by omega) hu).imp (fun ht => pay n ht hf) (fun ht => pay (n+1) ht hg)
  · apply right.not_ge
    apply card_le_card
    intro n hn
    obtain ⟨hh,hf,hp⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hh
    refine mem_filter.mpr ⟨hn,pay n ?_ hf⟩
    refine (hpairs n (by omega) hu).resolve_right fun ht => ?_
    have hbound (i : ℕ) (hi : i ∈ A) : i < (n+1)^1 * (1+1) := by
      rw [pow_one]
      have := hrange i hi
      omega
    have hsmall : 1 * Nat.factorial 1 < n+1 := by simpa using hp.one_lt
    exact absent hs (fun i hi => hpos.trans_le (hrange i hi).1) hp (by decide : 0 < 1)
      hbound hsmall _ ht (by rw [pow_one])

end
end Gap287

/-
A finite interval of the original gap question. We use the upstream definition
of the maximum gap. None of the upstream open conjectures enter the proof.
-/
open Real Finset
namespace Gap287

/-- A walk in steps of at most two ending above two missing sites must
have started above both. This also applies to other pairs of missing sites. -/
theorem above_holes {r z : ℕ} (s : Fin (r+1) → ℕ)
    (hg : Erdos287.max_gap (r+1) s < 3)
    (hlast : z+2 ≤ s (Fin.last r))
    (holes : ∀ i, s i ≠ z ∧ s i ≠ z+1) (i : Fin (r+1)) :
    z+2 ≤ s i := by
  induction i using Fin.reverseInduction with
  | last => exact hlast
  | cast i ih =>
    have hstep : s i.succ - s i.castSucc ≤ Erdos287.max_gap (r+1) s :=
      Finset.le_sup (f := fun j : Fin (r+1-1) =>
        s ⟨j.val+1,by omega⟩ - s ⟨j.val,by omega⟩) (mem_univ i)
    have := holes i.castSucc
    omega

end Gap287

/-
A finite decision criterion for the middle interval. There are no assertions
of a count, a tail estimate, or a theorem outside the specified hypotheses.
-/

open Finset
namespace Gap287

def Safe (M : ℕ) : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0,by omega⟩ → ∑ i, 1/(s i:ℝ) = 1 →
    s ⟨k-1,by omega⟩ = M → 3 ≤ Erdos287.max_gap k s

/-- The two alternative pure counting tests each imply the original result
at the given maximum. -/
theorem gap_of_enough {M : ℕ} (h : Enough M) : Safe M := by
  intro k hk s hmono hfirst hs he
  cases k with
  | zero => omega
  | succ r =>
    change s (Fin.last r) = M at he
    change 1 < s 0 at hfirst
    subst M
    let A := univ.image s
    have hmem (i) : s i ∈ A := mem_image_of_mem _ (mem_univ i)
    have hsum : mass A = 1 := by
      unfold mass A
      rw [sum_image hmono.injective.injOn,hs]
    have hrange : ∀ n ∈ A, s 0 ≤ n ∧ n ≤ s (Fin.last r) := by
      intro n hn
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      exact ⟨hmono.monotone (Fin.zero_le i),hmono.monotone (Fin.le_last i)⟩
    by_contra! hg
    have hpairs : ∀ n, s 0 ≤ n → n < s (Fin.last r) → n ∈ A ∨ n+1 ∈ A := by
      intro n hl hu
      by_contra! ho
      have hholes (i) : s i ≠ n ∧ s i ≠ n+1 :=
        ⟨fun h => ho.1 (h ▸ hmem i),fun h => ho.2 (h ▸ hmem i)⟩
      have hhi : n+2 ≤ s (Fin.last r) := by
        have := hholes (Fin.last r)
        omega
      have := above_holes s hg hhi hholes 0
      omega
    have hlt : s 0 < s (Fin.last r) :=
      hmono (Fin.lt_def.mpr (by simp; omega))
    exact fails_tests (Nat.zero_lt_one.trans hfirst) hlt hrange (hmem 0)
      (hmem (Fin.last r)) hpairs hsum h

end Gap287

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R3.H2 := by
  intro M h
  exact Gap287.gap_of_enough (M := M) h
