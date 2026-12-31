import G41Main
import G40Starts
import G38Defect

/-! A direct sign for the minimum over retained row masks versus the independent
upper cutoff on grid mass. The lower bound is valid even after dropping every
contact other than the two compulsory omissions. -/

namespace Gap287.G41.Compare
open Finset G40.Starts
open scoped Classical
set_option maxHeartbeats 2100000

variable {l N P h K z : ℕ} {d : Problem l N}

/-- Nonemptiness of the mass optimization needs no assumption on exact lists. -/
theorem candidate (large : 6 < N) (hd : N ∣ P) : (massStarts N P).Nonempty := by
  let A : Finset ℕ := {2, 3, 6}
  have one : G40.mass A = 1 := by norm_num [G40.mass, A]
  have off : Disjoint A {N} := by simp [A]; omega
  have gridN : G40.grid P {N} := by
    refine ⟨G40.code P {N}, G40.codeMass ?_ ?_⟩
    · simpa using (show 0 < N by omega)
    · simpa using hd
  refine ⟨2, mem_filter.mpr ⟨mem_Icc.mpr (by omega), A ∪ {N}, ?_, ?_,
    G40.gridUnion off (unitGrid P one) gridN, ?_⟩⟩
  · intro i hi
    simp only [A, mem_union, mem_insert, mem_singleton] at hi
    exact mem_Icc.mpr (by omega)
  · exact mem_union_right _ (mem_singleton_self _)
  · rw [G40.massUnion off, one]
    exact le_add_of_nonneg_right (G40.nonnegative _)

/-- Telescope as in G33, with arbitrary subsets of mass at least one. -/
private lemma logSum {x y : ℕ} (hx : 0 < x) (hy : x ≤ y) :
    ∑ n ∈ Ioc x y, 1 / (n : ℝ) ≤ Real.log y - Real.log x := by
  induction y, hy using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ioc_succ_top hm]
    have ha : (0 : ℝ) < m := by exact_mod_cast hx.trans_le hm
    have hb : (0 : ℝ) < ↑(m+1 : ℕ) := by positivity
    have hv := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at hv
    have eq : 1 / (↑(m+1 : ℕ) : ℝ) + ((m : ℝ) / ↑(m+1 : ℕ) - 1) = 0 := by
      push_cast
      field_simp
      ring
    linarith

theorem upper (c : (massStarts N P).Nonempty) : 2718 * (U c - 1) < 1000*N := by
  have hm : U c ∈ massStarts N P := max'_mem _ _
  obtain ⟨a, A, sub, _, _, hi⟩ := mem_filter.mp hm
  obtain ⟨lo, top⟩ := mem_Icc.mp a
  by_contra! bad
  have low : 0 < U c - 1 := by omega
  have cap : U c - 1 ≤ N := by omega
  have touch : A ⊆ Ioc (U c - 1) N := by
    intro n hn
    have := mem_Icc.mp (sub hn)
    exact mem_Ioc.mpr (by omega)
  have short : G40.mass A < 1 := by
    unfold G40.mass
    apply (sum_le_sum_of_subset_of_nonneg touch (fun i _ _ => by positivity)).trans_lt
    apply (logSum low cap).trans_lt
    have zl : (0 : ℝ) < ↑(U c - 1 : ℕ) := by exact_mod_cast low
    have ml : (0 : ℝ) < N := zl.trans_le (by exact_mod_cast cap)
    have bound : 1000*(N : ℝ) ≤ 2718*↑(U c - 1 : ℕ) := by exact_mod_cast bad
    rw [← Real.log_div ml.ne' zl.ne', Real.log_lt_iff_lt_exp (by positivity), div_lt_iff₀ zl]
    linarith [mul_lt_mul_of_pos_right Real.exp_one_gt_d9 zl]
  exact short.not_ge hi

/-- A retained family can be larger than the true mask catalogue.
No feasibility of a completion and no information about other edges is used. -/
structure Rows (d : Problem l N) (P h K : ℕ) : Prop where
  start : 2 ≤ l
  positive : 0 < P
  support : P ∣ ∏ j ∈ Icc 1 h, j
  grid : ∀ Y ∈ d.masks, G40.grid P Y
  contains : ∀ p, p.Prime → h < p → N / p < K →
      ∀ i ∈ Icc l N, p ∣ i → i ∈ d.H

theorem dead (rows : Rows d P h K) {p : ℕ} (good : G32.GoodPrime N p)
    (big : h < p) (short : N / p < K) (hz : z ∈ Icc l N) (hzp : p ∣ z) :
    z ∈ d.H ∧ ∀ Y ∈ d.masks, z ∉ Y := by
  refine ⟨rows.contains p good.1 big short z hz hzp, ?_⟩
  intro Y hy mem
  have sub : Y ⊆ Icc 2 N := by
    intro i hi
    obtain ⟨low,high⟩ := mem_Icc.mp (d.bounded (d.legal Y hy hi))
    exact mem_Icc.mpr ⟨rows.start.trans low,high⟩
  obtain ⟨num, hs⟩ := rows.grid Y hy
  have hp := G38.denominator good sub hs rows.positive hzp mem
  apply G40.prodAvoids good.1 (X := Icc 1 h) _ (dvd_trans hp rows.support)
  intro i hi dvd
  obtain ⟨lo, high⟩ := mem_Icc.mp hi
  have := Nat.le_of_dvd lo dvd
  omega

theorem lower (rows : Rows d P h K) {p q : ℕ}
    (gp : G32.GoodPrime N p) (p1 : h < p) (p2 : N / p < K)
    (gq : G32.GoodPrime N q) (q1 : h < q) (q2 : N / q < K)
    (hz : l ≤ z) (top : z+1 ≤ N) (pd : p ∣ z) (qd : q ∣ z+1) :
    z+2 ≤ T d := by
  obtain ⟨in1, out1⟩ := dead rows gp p1 p2 (mem_Icc.mpr (by omega)) pd
  obtain ⟨in2, out2⟩ := dead rows gq q1 q2 (mem_Icc.mpr (by omega)) qd
  obtain ⟨Y, mask, w⟩ := (earliest d).1
  exact (cutBound.mp (localBounds w).1).2 z in1 in2 (out1 Y mask) (out2 Y mask)

variable {S D u : ℕ} {X : Finset ℕ} {f : ℕ → ℕ → ℝ} {a c : ℕ → ℕ → ℕ}

/-- The extra size data come from the very same label and argument. -/
def ShortHits (N D u h K : ℕ) (X : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (a c : ℕ → ℕ → ℕ) : Prop :=
  ∀ n ∈ X, ∀ i ∈ range 11, f n i ≠ 0 →
    ∃ p, G32.GoodPrime N p ∧ h < p ∧ N / p < K ∧ D*n + (u+a n i) = c n i * p

/-- Use the original shifts, with the sharper location and the two site primes.
The threshold uses the true minimum and maximum from G40. -/
theorem compare (g : Geometry N S D u X f a c) (sz : ShortHits N D u h K X f a c)
    (rows : Rows d P h K) (early : 100*l ≤ 37*N) (nonempty : (massStarts N P).Nonempty)
    {n i j : ℕ} (hn : n ∈ X) (ih : i ∈ range 11) (fi : f n i ≠ 0)
    (jh : j ∈ range 11) (fj : f n j ≠ 0) (lo : i+3 ≤ j) (hi : j ≤ i+8) :
    10000 * U nonempty + 65*N < 10000 * T d := by
  let δ := a n j - a n i
  obtain ⟨dl,du⟩ := distance g hn ih fi jh fj lo hi
  change 29999*S ≤ 10000*δ at dl
  change 10000*δ ≤ 80001*S at du
  have dp : 0 < δ := by have := g.positive; omega
  obtain ⟨p,hp,p1,p2,ep⟩ := sz n hn i ih fi
  obtain ⟨q,hq,q1,q2,eq⟩ := sz n hn j jh fj
  obtain ⟨⟨v,hv⟩,⟨t,ht⟩⟩ := g.divides n hn i ih fi j jh fj lo hi
  let z := v*p
  have zeq : δ*z = D*n + (u+a n i) := by rw [ep,hv,Nat.mul_assoc]
  have next : z+1 = t*q := by
    apply Nat.eq_of_mul_eq_mul_left dp
    rw [Nat.mul_add,zeq,Nat.mul_one,← Nat.mul_assoc,← ht,← eq]
    omega
  have pd : p ∣ z := dvd_mul_left p v
  have qd : q ∣ z+1 := next.symm ▸ dvd_mul_left q t
  obtain ⟨low,high⟩ := g.interval n hn
  have position : 29970*N < 80001*z := by
    have cap := Nat.mul_le_mul_right z du
    rw [Nat.mul_assoc,Nat.mul_assoc,zeq] at cap
    by_contra! bad
    have conflict := Nat.mul_le_mul_left S bad
    rw [Nat.mul_left_comm S 29970 N, Nat.mul_left_comm S 80001 z] at conflict
    omega
  have top : z+1 ≤ N := by
    have floor := Nat.mul_le_mul_right N dl
    rw [Nat.mul_assoc,Nat.mul_assoc] at floor
    have small := (g.shift n hn j jh fj).2.2
    apply Nat.le_of_mul_le_mul_left _ dp
    rw [next,← Nat.mul_assoc,← ht,← eq]
    omega
  have lowT := lower rows hp p1 p2 hq q1 q2 (by omega : l ≤ z) top pd qd
  have highU := upper nonempty
  omega

theorem fromMoments {w R Q : ℕ → ℝ} {t : ℝ}
    (g : Geometry N S D u X f a c) (sz : ShortHits N D u h K X f a c)
    (rows : Rows d P h K) (early : 100*l ≤ 37*N) (large : 6 < N) (hd : N ∣ P)
    (hn : ∀ n ∈ X, 0 ≤ w n) (ht : 35 ≤ t)
    (mass : ∑ n ∈ X, w n * R n ^ 2 ≤ 1.00001)
    (hit : 0.99999*t ≤ ∑ n ∈ X, w n * R n ^ 2 * ∑ i ∈ range 11, f n i)
    (sq : ∑ n ∈ X, w n * R n ^ 2 * (∑ i ∈ range 11, f n i ^ 2) ≤
          1.00001*t + 3.398*t^2/11)
    (cross : ∑ n ∈ X, w n * R n * Q n ≤ 0.00001*t)
    (extra : ∑ n ∈ X, w n * Q n ^ 2 ≤ 0.47401*t + 0.00001*t^2)
    (mixed : 0.47399*t - 0.00001*t^2 ≤
       ∑ n ∈ X, w n * R n * Q n * ∑ i ∈ range 11, f n i) :
    10000 * U (candidate large hd) + 65*N < 10000 * T d := by
  obtain ⟨n,nh,_,ih,fi,_,jh,fj,lo,hi⟩ := separated hn ht mass hit sq cross extra mixed
  exact compare g sz rows early (candidate large hd) nh ih fi jh fj lo hi

#print axioms candidate
#print axioms upper
#print axioms dead
#print axioms lower
#print axioms compare
#print axioms fromMoments
end Gap287.G41.Compare
