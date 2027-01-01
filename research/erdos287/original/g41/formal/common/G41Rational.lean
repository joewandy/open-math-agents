import G41Charge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Consequences for actual lists. The prime function is defined on sites,
so a pair that is hit twice charges two distinct primes. -/
namespace Gap287.G41.Common
open Finset Real
set_option maxHeartbeats 2200000

/-- All missed consecutive pairs strictly inside the span. -/
def gaps (A : Finset ℕ) (M : ℕ) (last : M ∈ A) : Finset ℕ :=
  (Ioo (A.min' ⟨M,last⟩) M).filter (fun z => z+1 < M ∧ z ∉ A ∧ z+1 ∉ A)

/-- Distinct large prime factors of a positive integer. -/
noncomputable def largeFactors (M d : ℕ) : Finset ℕ :=
  d.primeFactors.filter (fun q : ℕ => (M:ℝ)^(0.99:ℝ) < (q:ℝ))

/-- The reduced rational denominator of a finite reciprocal sum. -/
noncomputable def denominator (A : Finset ℕ) : ℕ :=
  (∑ n ∈ A, (1:ℚ) / n).den

/-- The stronger common-pair assertion. The threshold is 2.997/8.0001. -/
structure CommonSet (M k a b : ℕ) (Y : Finset ℕ) (p : ℕ → ℕ) : Prop where
  pos : 0 < a ∧ 0 < b
  small : (a:ℝ) < (log M)^(1/8:ℝ) ∧ (b:ℝ) < (log M)^(1/8:ℝ)
  coprime : a.Coprime b
  size : (M:ℝ) / (log M)^(250*k) < Y.card
  power : (M:ℝ)^(0.999:ℝ) < (M:ℝ) / (log M)^(250*k)
  separated : ∀ i ∈ Y, ∀ j ∈ Y, i < j → i+1 < j
  positions : ∀ z ∈ Y, 29970*M < 80001*z ∧ z+1 ≤ M ∧ z = a*p z ∧ z+1 = b*p (z+1)
  good : ∀ x ∈ sites Y, G32.GoodPrime M (p x) ∧ (M:ℝ)^(0.99:ℝ) < (p x:ℝ) ∧ p x ∣ x
  distinct : Set.InjOn p ↑(sites Y)

variable {M k a b d : ℕ} {Y A : Finset ℕ} {p : ℕ → ℕ}

theorem reduced (A : Finset ℕ) :
    0 < denominator A ∧ ∃ num : ℕ, (denominator A:ℝ) * mass A = num := by
  let r := ∑ n ∈ A, (1:ℚ) / n
  have eq : mass A = (r:ℝ) := by simp [mass,r]
  have pos : 0 < r.den := r.den_pos
  have rn : 0 ≤ r.num := Rat.num_nonneg.mpr (sum_nonneg fun _ _ => by positivity)
  refine ⟨pos,r.num.natAbs,?_⟩
  change (r.den:ℝ) * mass A = _
  rw [eq,Rat.cast_def,Nat.cast_natAbs,abs_of_nonneg rn]
  field_simp

private lemma harmonic {x y : ℕ} (hx : 0 < x) (hy : x ≤ y) :
    ∑ n ∈ Ioc x y, 1 / (n : ℝ) ≤ log y - log x := by
  induction y, hy using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ioc_succ_top hm]
    have ha : (0 : ℝ) < m := by exact_mod_cast hx.trans_le hm
    have hb : (0 : ℝ) < ↑(m+1 : ℕ) := by positivity
    have hv := log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at hv
    have eq : 1 / (↑(m+1 : ℕ) : ℝ) + ((m : ℝ) / ↑(m+1 : ℕ) - 1) = 0 := by
      push_cast
      field_simp
      ring
    linarith

/-- The entire harmonic tail after a late start has mass below .99. -/
theorem startBound (big : 10000 ≤ M) (sub : A ⊆ Icc 2 M) (last : M ∈ A)
    (heavy : 0.99 ≤ mass A) : 80001 * A.min' ⟨M,last⟩ ≤ 29970*M := by
  by_contra! late
  let m := A.min' ⟨M,last⟩
  have bd : 2 ≤ m ∧ m ≤ M := mem_Icc.mp (sub (min'_mem A _))
  have lo : 0 < m - 1 := by omega
  have hi : m - 1 ≤ M := by omega
  have tail : A ⊆ Ioc (m-1) M := by
    intro n hn
    have : m ≤ n := min'_le A n hn
    exact mem_Ioc.mpr ⟨by omega,(mem_Icc.mp (sub hn)).2⟩
  have exp99 : 2.68 < exp 0.99 := by
    rw [show (0.99:ℝ) = 1 + (-0.01) by norm_num,exp_add]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-0.01)) (exp_pos 1).le,
      exp_one_gt_d9]
  have cap : mass A < 0.99 := by
    apply (sum_le_sum_of_subset_of_nonneg tail (fun i _ _ => by positivity)).trans_lt
    apply (harmonic lo hi).trans_lt
    have ml : (0:ℝ) < M := by exact_mod_cast lo.trans_le hi
    have xl : (0:ℝ) < ↑(m-1 : ℕ) := by exact_mod_cast lo
    have bound : 100*(M:ℝ) ≤ 268*↑(m-1 : ℕ) := by
      exact_mod_cast (show 100*M ≤ 268*(m-1) by omega)
    rw [← log_div ml.ne' xl.ne',log_lt_iff_lt_exp (by positivity),div_lt_iff₀ xl]
    linarith only [bound,mul_lt_mul_of_pos_right exp99 xl]
  exact cap.not_ge heavy

/-- Each distinct large prime contributes at least .99 log M to log d. -/
theorem factorLog (mp : 0 < M) (dp : 0 < d) :
    0.99 * ((largeFactors M d).card:ℝ) * log M ≤ log d := by
  let F := largeFactors M d
  have sub : F ⊆ d.primeFactors := filter_subset ..
  have dv : (∏ q ∈ F, q) ∣ d :=
    dvd_trans (prod_dvd_prod_of_subset F d.primeFactors id sub) (Nat.prod_primeFactors_dvd d)
  have mp' : (0:ℝ) < M := by exact_mod_cast mp
  have pos (q) (hq : q ∈ F) : 0 < (q:ℝ) := by
    exact_mod_cast (Nat.mem_primeFactors.mp (sub hq)).1.pos
  have le : (∏ q ∈ F, (q:ℝ)) ≤ (d:ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd dp dv
  apply le_trans _ (log_le_log (prod_pos pos) le)
  rw [log_prod (fun q hq => (pos q hq).ne')]
  have localBound (q) (hq : q ∈ F) : 0.99 * log M ≤ log q := by
    rw [← log_rpow mp']
    exact log_le_log (by positivity) (mem_filter.mp hq).2.le
  have h := sum_le_sum localBound
  rw [sum_const,nsmul_eq_mul] at h
  change 0.99 * (F.card:ℝ) * log M ≤ _
  linarith only [h]

/-- A missed pair in the span separates two successive elements by at least three. -/
theorem gapOfMiss {z : ℕ} {last : M ∈ A} (hz : z ∈ gaps A M last) : G32.Gap A := by
  obtain ⟨lo,hi,l,r⟩ := mem_filter.mp hz
  have first := (mem_Ioo.mp lo).1
  let L := A.filter (fun n => n < z)
  let R := A.filter (fun n => z ≤ n)
  have hl : L.Nonempty := ⟨_,mem_filter.mpr ⟨min'_mem A _,first⟩⟩
  have hr : R.Nonempty := ⟨M,mem_filter.mpr ⟨last,by omega⟩⟩
  obtain ⟨a',az⟩ := mem_filter.mp (L.max'_mem hl)
  obtain ⟨b',zb⟩ := mem_filter.mp (R.min'_mem hr)
  have ne : R.min' hr ≠ z := fun e => l (e ▸ b')
  have ne' : R.min' hr ≠ z+1 := fun e => r (e ▸ b')
  refine ⟨_,a',_,b',by omega,?_⟩
  intro n hn
  rcases lt_or_ge n z with h|h
  · exact Or.inl (le_max' L n (mem_filter.mpr ⟨hn,h⟩))
  · exact Or.inr (min'_le R n (mem_filter.mpr ⟨hn,h⟩))

theorem CommonSet.omitted (h : CommonSet M k a b Y p)
    (sub : A ⊆ Icc 2 M) (one : mass A = 1) : ∀ z ∈ Y, z ∉ A ∧ z+1 ∉ A := by
  intro z hz
  have l := h.good z (mem_union_left _ hz)
  have r := h.good (z+1) (mem_union_right _ (mem_image.mpr ⟨z,hz,rfl⟩))
  exact ⟨G32.excluded l.1 sub one l.2.2,G32.excluded r.1 sub one r.2.2⟩

theorem CommonSet.allInside (h : CommonSet M k a b Y p) (big : 10000 ≤ M)
    (sub : A ⊆ Icc 2 M) (last : M ∈ A) (one : mass A = 1) : Y ⊆ gaps A M last := by
  have early := startBound big sub last (by rw [one]; norm_num)
  intro z hz
  obtain ⟨lo,hi,_⟩ := h.positions z hz
  obtain ⟨l,r⟩ := h.omitted sub one z hz
  have lt := lt_of_le_of_ne hi (fun e => r (e.symm ▸ last))
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,lt,l,r⟩

/-- Count actual distinct prime factors of the reduced rational denominator. -/
theorem CommonSet.charge (h : CommonSet M k a b Y p)
    (sub : A ⊆ Icc 2 M) (last : M ∈ A) (early : 80001 * A.min' ⟨M,last⟩ ≤ 29970*M) :
    Y.card ≤ (gaps A M last).card + (largeFactors M (denominator A)).card := by
  obtain ⟨dp,_,hs⟩ := reduced A
  apply inSpan h.separated h.good h.distinct sub hs dp last
  intro z hz
  obtain ⟨lo,hi,_⟩ := h.positions z hz
  exact ⟨by omega,hi⟩

theorem CommonSet.chargeOfMass (h : CommonSet M k a b Y p) (big : 10000 ≤ M)
    (sub : A ⊆ Icc 2 M) (last : M ∈ A) (heavy : 0.99 ≤ mass A) :
    Y.card ≤ (gaps A M last).card + (largeFactors M (denominator A)).card :=
  h.charge sub last (startBound big sub last heavy)

theorem CommonSet.logDen (h : CommonSet M k a b Y p) (big : 10000 ≤ M)
    (sub : A ⊆ Icc 2 M) (last : M ∈ A) (heavy : 0.99 ≤ mass A) (dense : ¬G32.Gap A) :
    0.99 * (M:ℝ)^(0.999:ℝ) * log M < log (denominator A) := by
  have none : gaps A M last = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun _ hz => dense (gapOfMiss hz))
  have le := h.chargeOfMass big sub last heavy
  rw [none,card_empty,zero_add] at le
  have lt : (M:ℝ)^(0.999:ℝ) < (largeFactors M (denominator A)).card :=
    (h.power.trans h.size).trans_le (Nat.cast_le.mpr le)
  apply lt_of_lt_of_le _ (factorLog (M:=M) (by omega) (reduced A).1)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left lt (by norm_num))
    (log_pos (by exact_mod_cast (show 1 < M by omega)))

/-- In increasing-list notation, the denominator here is computed after
summing in ℚ, and the hypothesis on the steps concerns successive indices. -/
theorem CommonSet.orderedLog (h : CommonSet M k a b Y p) (big : 10000 ≤ M)
    {m : ℕ} (hm : 0 < m) (s : Fin m → ℕ) (mono : StrictMono s)
    (first : 1 < s ⟨0,hm⟩) (last : s ⟨m-1,by omega⟩ = M)
    (heavy : 0.99 ≤ ∑ i, 1 / (s i:ℝ))
    (step : ∀ i j : Fin m, j.val = i.val+1 → s j ≤ s i+2) :
    0.99 * (M:ℝ)^(0.999:ℝ) * log M < log (∑ i, (1:ℚ) / s i).den := by
  let A := univ.image s
  have endpt : M ∈ A := last ▸ mem_image_of_mem s (mem_univ _)
  have sub : A ⊆ Icc 2 M := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    refine mem_Icc.mpr ⟨first.trans_le (mono.monotone (Fin.le_def.mpr (Nat.zero_le _))),?_⟩
    rw [← last]
    exact mono.monotone (Fin.le_def.mpr (show i.val ≤ m-1 by omega))
  have massA : 0.99 ≤ mass A := by
    unfold mass A
    rwa [sum_image mono.injective.injOn]
  have dense : ¬ G32.Gap A := by
    rintro ⟨x,hx,y,hy,far,cut⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have ij : i.val < j.val := Fin.lt_def.mp (mono.lt_iff_lt.mp (by omega))
    let t : Fin m := ⟨i.val+1,by omega⟩
    have above := mono (show i < t from Fin.lt_def.mpr (Nat.lt_succ_self _))
    have close := step i t rfl
    have := cut (s t) (mem_image_of_mem s (mem_univ _))
    omega
  have key := h.logDen big sub endpt massA dense
  unfold denominator A at key
  rwa [sum_image mono.injective.injOn] at key

#print axioms reduced
#print axioms startBound
#print axioms factorLog
#print axioms gapOfMiss
#print axioms CommonSet.omitted
#print axioms CommonSet.allInside
#print axioms CommonSet.charge
#print axioms CommonSet.chargeOfMass
#print axioms CommonSet.logDen
#print axioms CommonSet.orderedLog
end Gap287.G41.Common
