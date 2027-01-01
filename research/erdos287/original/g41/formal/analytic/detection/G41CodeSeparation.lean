import G41CodeThreshold
import G41ClassicalTests

/-! Finite expansions with complex coefficients. Each new intersection
keeps all slot variables. In particular no average over the common
short product or the auxiliary primes is taken. -/
noncomputable section
namespace Gap287.G41.Slot
open Finset Erdos287 Erdos287.FactorableUpper
open scoped Classical
set_option maxHeartbeats 1000000

variable {ι : Type} [Fintype ι] {N r s : ℝ}

def Spans (N : ℝ) (f : (ι → ℕ) → ℂ) (r : ℝ) : Prop :=
  ∃ (J : Type) (T : Finset J) (z : J → ℂ) (w : J → ι → ℕ → ℂ),
    (∑ j ∈ T, ‖z j‖) ≤ r ∧
    (∀ j i a, ‖w j i a‖ ≤ 1) ∧
    ∀ p, (∀ i, 1 ≤ p i) → (∀ i, (p i : ℝ) ≤ N) →
       f p = ∑ j ∈ T, z j * ∏ i, w j i (p i)

variable {f g : (ι → ℕ) → ℂ}

theorem Spans.change (h : Spans N f r) (b : r ≤ s)
    (e : ∀ p, (∀ i, 1 ≤ p i) → (∀ i, (p i : ℝ) ≤ N) → g p = f p) :
    Spans N g s := by
  obtain ⟨J,T,z,w,hz,hw,he⟩ := h
  exact ⟨J,T,z,w,hz.trans b,hw,fun p a c => (e p a c).trans (he p a c)⟩

theorem span_one : Spans N (fun _ : ι → ℕ => (1:ℂ)) 1 := by
  refine ⟨Unit,{()},fun _ => 1,fun _ _ _ => 1,by simp,by simp,?_⟩
  intro p hp hq
  simp

theorem Spans.add (h : Spans N f r) (k : Spans N g s) :
    Spans N (fun p => f p + g p) (r+s) := by
  obtain ⟨J,T,z,w,hz,hw,he⟩ := h
  obtain ⟨K,U,y,v,hy,hv,hg⟩ := k
  refine ⟨J ⊕ K,T.disjSum U,Sum.elim z y,Sum.elim w v,?_,?_,?_⟩
  · rw [sum_disjSum]
    exact add_le_add hz hy
  · intro j i a
    cases j with
    | inl j => exact hw j i a
    | inr j => exact hv j i a
  · intro p hp hq
    dsimp only
    rw [sum_disjSum,he p hp hq,hg p hp hq]
    rfl

theorem Spans.neg (h : Spans N f r) : Spans N (fun p => -f p) r := by
  obtain ⟨J,T,z,w,hz,hw,he⟩ := h
  refine ⟨J,T,fun j => -z j,w,by simpa only [norm_neg] using hz,hw,?_⟩
  intro p hp hq
  simp only [he p hp hq,neg_mul,sum_neg_distrib]

theorem Spans.mul (h : Spans N f r) (k : Spans N g s) :
    Spans N (fun p => f p * g p) (r*s) := by
  obtain ⟨J,T,z,w,hz,hw,he⟩ := h
  obtain ⟨K,U,y,v,hy,hv,hg⟩ := k
  refine ⟨J × K,T ×ˢ U,fun j => z j.1 * y j.2,
    fun j i a => w j.1 i a * v j.2 i a,?_,?_,?_⟩
  · rw [sum_product]
    simp only [norm_mul,← mul_sum,← sum_mul]
    exact mul_le_mul hz hy (by positivity)
      (le_trans (sum_nonneg fun _ _ => norm_nonneg _) hz)
  · intro j i a
    rw [norm_mul]
    simpa only [mul_one] using mul_le_mul (hw j.1 i a) (hv j.2 i a) (norm_nonneg _) zero_le_one
  · intro p hp hq
    dsimp only
    rw [he p hp hq,hg p hp hq,sum_product,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [prod_mul_distrib]
    ring

theorem span_interval (hN : (10:ℝ)^30 ≤ N) [NeZero (codeModulus N)]
    (c : ι → ℕ → ZMod (codeModulus N)) (A : ℤ) (L : ℕ) (b : L ≤ codeModulus N) :
    Spans N (fun p => intervalCount (codeModulus N) A L (∑ i, c i (p i)))
      (15 * Real.log N) := by
  refine ⟨ZMod (codeModulus N), univ,intervalCoefficient _ A L,
    fun m i a => ZMod.stdAddChar (m * c i a),
    (intervalCoefficient_l1 A b).trans (Codes.codeModulus_log_budget hN),?_,?_⟩
  · exact fun _ _ _ => le_of_eq (Kloosterman.stdAddChar_norm _)
  · intro p hp hq
    dsimp only
    rw [intervalCount_fourier]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum,stdAddChar_sum]

theorem span_order (hN : (10:ℝ)^30 ≤ N) (i j : ι) :
    Spans N (fun p => if p i < p j then (1:ℂ) else 0) (15 * Real.log N) := by
  have : NeZero (codeModulus N) := ⟨Codes.codeModulus_ne_zero hN⟩
  let z := fun a => (logCode (codeScale N) a : ZMod (codeModulus N))
  let c := fun (k : ι) (a : ℕ) =>
    (if k = j then z a else 0) - (if k = i then z a else 0)
  refine (span_interval hN c 1 (codeModulus N / 2) (Nat.div_le_self _ _)).change le_rfl ?_
  intro p hp hq
  rw [← Codes.order_interval_detection hN (hp i) (hp j) (hq i) (hq j)]
  simp only [c,z,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]

theorem span_product (hN : (10:ℝ)^30 ≤ N)
    (a : ι → ℕ) (D : ℝ) (hd : 1 < D) (hu : D ≤ N) (ha : ∑ i, a i ≤ 10^18+2) :
    Spans N (fun p => if ((∏ i, p i ^ a i:ℕ):ℝ) < D then (1:ℂ) else 0)
      (15 * Real.log N) := by
  have : NeZero (codeModulus N) := ⟨Codes.codeModulus_ne_zero hN⟩
  have hn := Codes.codeThreshold_no_wrap hN hd hu
  let c := fun i m => (↑(a i * logCode (codeScale N) m) : ZMod (codeModulus N))
  refine (span_interval hN c 0 (codeThreshold N D + 1) (by omega)).change le_rfl ?_
  intro p hp hq
  rw [← Codes.product_interval_detection a p hp hN hq hd hu ha]
  simp only [c,codeLinear,Nat.cast_sum]

theorem span_test (hN : (10:ℝ)^30 ≤ N) (t : Test ι) (ht : t.bounded N) :
    Spans N (fun p => if t.holds p then (1:ℂ) else 0) (50 * Real.log N) := by
  have h₁ : 1 ≤ Real.log N := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^2)
      (le_trans (by norm_num : (2:ℝ)^2 ≤ 10^30) hN)
    rw [Real.log_pow] at h
    push_cast at h
    linarith only [h,Real.log_two_gt_d9]
  cases t with
  | lt i j =>
    refine (span_order hN i j).change (by linarith) ?_
    intro p hp hq
    by_cases h : p i < p j <;> simp [Test.holds,h]
  | ne i j =>
    refine ((span_order hN i j).add (span_order hN j i)).change (by linarith) ?_
    intro p hp hq
    simp only [Test.holds]
    rcases lt_trichotomy (p i) (p j) with h | h | h
    · simp [h,h.ne,not_lt.mpr h.le]
    · simp [h]
    · simp [h,h.ne',not_lt.mpr h.le]
  | prod a D b =>
    obtain ⟨hd,hu,ha⟩ := ht
    have h := span_product hN a D hd hu ha
    cases b with
    | false =>
      refine (span_one.add h.neg).change (by linarith) ?_
      intro p hp hq
      by_cases e : ((∏ i, p i ^ a i:ℕ):ℝ) < D
      · have z : ¬(Test.prod a D false).holds p := fun h => h e
        rw [ite_eq_right z,ite_eq_left e];ring
      have z : (Test.prod a D false).holds p := e
      rw [ite_eq_left z,ite_eq_right e];ring
    | true =>
      refine h.change (by linarith) ?_
      intro p hp hq
      by_cases e : ((∏ i, p i ^ a i:ℕ):ℝ) < D <;> simp only [Test.holds,e,ite_true,ite_false]

theorem span_tests (hN : (10:ℝ)^30 ≤ N) (l : List (Test ι)) (h : Bounded l N) :
    Spans N (fun p => if Holds l p then (1:ℂ) else 0) ((50 * Real.log N)^l.length) := by
  induction l with
  | nil => simpa [Holds] using (span_one (ι:=ι) (N:=N))
  | cons t l ih =>
    have ht := span_test hN t (h.2 _ (by simp))
    have hl := ih ⟨by have := h.1; simp only [List.length_cons] at this; omega,
      fun a ha => h.2 _ (List.mem_cons_of_mem _ ha)⟩
    rw [List.length_cons,pow_succ']
    refine (ht.mul hl).change le_rfl ?_
    intro p hp hq
    have hiff : Holds (t::l) p ↔ t.holds p ∧ Holds l p := by simp [Holds]
    by_cases g : t.holds p <;> simp [hiff,g]


#print axioms Spans.change
#print axioms span_one
#print axioms Spans.add
#print axioms Spans.neg
#print axioms Spans.mul
#print axioms span_interval
#print axioms span_order
#print axioms span_product
#print axioms span_test
#print axioms span_tests
end Gap287.G41.Slot
