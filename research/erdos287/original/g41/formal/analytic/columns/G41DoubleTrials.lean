import G41DoublePairs
import G41DoubleLedger

/-! Counts of physical triples. Every admitted pair of short variables
places the long variable in a single progression. We retain the extra
one in the short progression count, even for large intersection. -/
noncomputable section
namespace Gap287.G41.Double
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

abbrev Trial := ℕ → ℕ → ℕ → Prop

def trials (N Y : ℕ) (T : Trial) :=
  ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, ∑ u ∈ Icc 0 Y, mark (T m n u)

def arrival (q a b : ℕ) : Trial := fun m n u =>
  relation q a b m n ∧ u*m ≡ a [MOD q]

def removal (D q a : ℕ) : Trial := fun m n u =>
  (relation q a a m n ∧ discarded D m n) ∧ u*m ≡ a [MOD q]

variable {T V W : Trial} {q a b Y N D : ℕ}

theorem trialsNonneg (N Y : ℕ) (T : Trial) : 0 ≤ trials N Y T :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => mark0 _

theorem trialsMono (N Y : ℕ) (h : ∀ m n u, T m n u → V m n u) :
    trials N Y T ≤ trials N Y V :=
  sum_le_sum fun m _ => sum_le_sum fun n _ => sum_le_sum fun u _ => markImp (h m n u)

theorem trialsAdd (N Y : ℕ) (h : ∀ m n u, T m n u → V m n u ∨ W m n u) :
    trials N Y T ≤ trials N Y V + trials N Y W := by
  unfold trials
  simp only [← sum_add_distrib]
  exact sum_le_sum fun m _ => sum_le_sum fun n _ => sum_le_sum fun u _ => markOr (h m n u)

theorem trialsUnion {I : Type*} (N Y : ℕ) (S : Finset I) (A : I → Trial)
    (h : ∀ m n u, T m n u → ∃ i ∈ S, A i m n u) :
    trials N Y T ≤ ∑ i ∈ S, trials N Y (A i) := by
  unfold trials
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro m _
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro n _
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun u _ => markUnion _ _ (h m n u)

theorem trialsFibres {I : Type*} (N Y : ℕ) (S : Finset I) (A : I → Trial)
    {K P : ℝ} (c : (S.card:ℝ) ≤ P) (p : 0 ≤ K)
    (k : ∀ i ∈ S, trials N Y (A i) ≤ K)
    (h : ∀ m n u, T m n u → ∃ i ∈ S, A i m n u) :
    trials N Y T ≤ P*K :=
  (trialsUnion N Y S A h).trans (sumCap c p k)

theorem trialsProgress (N Y q a : ℕ) (Q : ℕ → ℕ → Prop)
    (hq : ∀ m n, Q m n → m.Coprime q) :
    trials N Y (fun m n u => Q m n ∧ u*m ≡ a [MOD q]) ≤
      (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, mark (Q m n)) * ((Y:ℝ)/q+1) := by
  simp only [trials,sum_mul]
  apply sum_le_sum
  intro m _
  apply sum_le_sum
  intro n _
  by_cases h : Q m n
  · rw [mark,ite_eq_left h,one_mul]
    apply progress
    intro i j hi hj
    have e := hi.2.trans hj.2.symm
    rw [Nat.mul_comm i m,Nat.mul_comm j m] at e
    exact Nat.ModEq.cancel_left_of_coprime (hq m n h).symm.gcd_eq_one e
  simp [mark,h]

theorem arrivalCost (N Y : ℕ) (ha : a.Coprime q) (b : ℕ) :
    trials N Y (arrival q a b) ≤ allBill N q * ((Y:ℝ)/q+1) :=
  (trialsProgress N Y q a (relation q a b) (fun _ _ h => h.1)).trans
    (mul_le_mul_of_nonneg_right (allPairs N ha b) (by positivity))

theorem removalCost (N Y : ℕ) (dp : 0 < D) (ha : a.Coprime q) :
    trials N Y (removal D q a) ≤ smallBill D N q * ((Y:ℝ)/q+1) :=
  (trialsProgress N Y q a (fun m n => relation q a a m n ∧ discarded D m n)
    (fun _ _ h => h.1.1)).trans (mul_le_mul_of_nonneg_right (smallPairs N D dp ha a)
      (by positivity))

theorem arrivalMany (N Y : ℕ) (L : Finset ℕ) {P : ℝ} (c : (L.card:ℝ) ≤ P)
    (e : ∀ a ∈ L, a.Coprime q) (h : ∀ m n u, T m n u → ∃ a ∈ L, ∃ b ∈ L, arrival q a b m n u) :
    trials N Y T ≤ P^2 * (allBill N q * ((Y:ℝ)/q+1)) := by
  apply trialsFibres N Y (L ×ˢ L) (fun ab => arrival q ab.1 ab.2)
  · rw [card_product,Nat.cast_mul,pow_two]
    exact mul_self_le_mul_self (Nat.cast_nonneg _) c
  · exact mul_nonneg (allBill0 _ (Nat.cast_nonneg _)) (by positivity)
  · exact fun ab hab => arrivalCost N Y (e _ (mem_product.mp hab).1) _
  intro m n u t
  obtain ⟨a,ha,b,hb,z⟩ := h m n u t
  exact ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,z⟩

theorem sumTrials {I : Type*} (N Y : ℕ) (S : Finset I) (A : I → Trial) (T : Trial)
    {K : ℝ} (h : ∀ m ∈ Icc 1 N, ∀ n ∈ Icc 1 N, ∀ u ∈ Icc 0 Y,
      (∑ i ∈ S, mark (A i m n u)) ≤ K * mark (T m n u)) :
    (∑ i ∈ S, trials N Y (A i)) ≤ K * trials N Y T := by
  simp only [trials,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro m hm
  rw [sum_comm]
  apply sum_le_sum
  intro n hn
  rw [sum_comm]
  exact sum_le_sum fun u hu => h m hm n hn u hu

theorem longProgress {S M P : ℝ} (sp : 0 < S) (pp : 1 ≤ P)
    (qlo : S ≤ q) (qhi : (q:ℝ) ≤ M) (ys : (Y:ℝ) ≤ M*P) :
    (Y:ℝ)/q+1 ≤ 2*M*P/S := by
  have qp := sp.trans_le qlo
  have mp := qp.trans_le qhi
  have p := zero_lt_one.trans_le pp
  calc
    _ ≤ M*P/S + M*P/S := add_le_add
      (div_le_div₀ (by positivity) ys sp qlo)
      ((le_div_iff₀ sp).mpr (by
        rw [one_mul]
        exact (qlo.trans qhi).trans (le_mul_of_one_le_right mp.le pp)))
    _ = _ := by ring

theorem arrivalScale {S M P : ℝ} {d : ℕ} (sp : 0 < S) (dp : 0 < d) (pp : 1 ≤ P)
    (qlo : S*d ≤ q) (qhi : (q:ℝ) ≤ M) (ys : (Y:ℝ) ≤ M*P) :
    P^2*(allBill N q * ((Y:ℝ)/q+1)) ≤
      (P^2*(2*M*P/S)) * (((N:ℝ)^2/S) * ((d:ℝ)^2)⁻¹ + N*(d:ℝ)⁻¹) := by
  have p : 0 < S*d := mul_pos sp (by positivity)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (allBillAnti N p qlo)
    (longProgress p pp qlo qhi ys) (by positivity) (allBill0 _ p.le)) (sq_nonneg P)).trans_eq
  unfold allBill
  simp only [div_eq_mul_inv,mul_inv,← inv_pow]
  ring

#print axioms arrivalMany
#print axioms arrivalScale
#print axioms sumTrials
end Gap287.G41.Double
