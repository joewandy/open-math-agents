import G41DoubleCount

/-! Count pairs in a permuted class, including a tail of their complete gcd.
No roughness condition on the short coefficients is used. -/
noncomputable section
namespace Gap287.G41.Double
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

def relation (q a b m n : ℕ) : Prop := m.Coprime q ∧ a*n ≡ b*m [MOD q]
def discarded (D m n : ℕ) := m = n ∨ D < Nat.gcd m n

def smallBill (D N : ℕ) (S : ℝ) := (N:ℝ) + ((N:ℝ)^2/S/D + N*(1+Real.log N))
def allBill (N : ℕ) (S : ℝ) := (N:ℝ)*((N:ℝ)/S+1)

variable {a b q : ℕ}

theorem relationClass (ha : a.Coprime q) {m i j : ℕ}
    (hi : relation q a b m i) (hj : relation q a b m j) :
    i ≡ j [MOD q] :=
  Nat.ModEq.cancel_left_of_coprime ha.symm.gcd_eq_one (hi.2.trans hj.2.symm)

theorem smallBill0 (D N : ℕ) {S : ℝ} (p : 0 ≤ S) : 0 ≤ smallBill D N S := by
  have h : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  unfold smallBill
  positivity

theorem allBill0 (N : ℕ) {S : ℝ} (p : 0 ≤ S) : 0 ≤ allBill N S := by
  unfold allBill
  positivity

theorem allPairs (N : ℕ) (ha : a.Coprime q) (b : ℕ) :
    (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, mark (relation q a b m n)) ≤ allBill N q := by
  apply (sum_le_sum (s:=Icc 1 N) (g:=fun _ => (N:ℝ)/q+1) (fun m _ =>
    progress (A:=1) (B:=N) (Q:=relation q a b m)
      (fun _ _ hi hj => relationClass ha hi hj))).trans_eq
  simp [allBill,mul_add]

theorem multiplesPair (N g : ℕ) (gp : 0 < g) (ha : a.Coprime q) (b : ℕ) :
    (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
      mark (relation q a b m n ∧ g ∣ m ∧ g ∣ n)) ≤
        ((N:ℝ)^2 / q) * ((g:ℝ)^2)⁻¹ + N * (g:ℝ)⁻¹ := by
  let K := (N:ℝ) / (g*q:ℕ) + 1
  have kz : 0 ≤ K := by unfold K; positivity
  have t (m : ℕ) :
      (∑ n ∈ Icc 1 N, mark (relation q a b m n ∧ g ∣ m ∧ g ∣ n)) ≤ mark (g ∣ m)*K := by
    by_cases d : g ∣ m
    · rw [show mark (g ∣ m) = 1 from ite_eq_left d,one_mul]
      apply progress
      intro i j hi hj
      have p : g.Coprime q := Nat.Coprime.of_dvd_left d hi.1.1
      exact (Nat.modEq_and_modEq_iff_modEq_mul p).mp
        ⟨(Nat.modEq_zero_iff_dvd.mpr hi.2.2).trans
          (Nat.modEq_zero_iff_dvd.mpr hj.2.2).symm,relationClass ha hi.1 hj.1⟩
    rw [show mark (g ∣ m) = 0 from ite_eq_right d,zero_mul]
    apply sum_nonpos
    intro n _
    simp [mark,d]
  apply (sum_le_sum (fun m _ => t m)).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (multiples N g gp) kz).trans_eq
  unfold K
  rw [Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv,← inv_pow]
  ring

theorem largePairs (N D : ℕ) (dp : 0 < D) (ha : a.Coprime q) (b : ℕ) :
    (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
      mark (relation q a b m n ∧ D < Nat.gcd m n)) ≤
      (N:ℝ)^2 / q / D + N*(1+Real.log N) := by
  apply le_trans _ (tailPrice D N dp (A:=(N:ℝ)^2/q) (B:=N) (by positivity) (by positivity))
  apply le_trans _ (sum_le_sum (fun g hg =>
    multiplesPair N g (dp.trans (mem_Ioc.mp hg).1) ha b))
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro m hm
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro n _
  apply markUnion
  intro h
  exact ⟨Nat.gcd m n,mem_Ioc.mpr ⟨h.2,
    (Nat.gcd_le_left n (mem_Icc.mp hm).1).trans (mem_Icc.mp hm).2⟩,
    h.1,Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩

theorem smallPairs (N D : ℕ) (dp : 0 < D) (ha : a.Coprime q) (b : ℕ) :
    (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
      mark (relation q a b m n ∧ discarded D m n)) ≤ smallBill D N q := by
  have d : (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, mark (m=n)) ≤ (N:ℝ) := by
    apply (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans_eq (by simp)
    intro m hm
    apply le_of_eq
    rw [marks]
    have e : ((Icc 1 N).filter fun n => m = n) = {m} := by
      ext n
      simp only [mem_filter,mem_singleton]
      exact ⟨fun h => h.2.symm,fun h => by subst n; exact ⟨hm,rfl⟩⟩
    rw [e,card_singleton,Nat.cast_one]
  apply le_trans _ (add_le_add d (largePairs N D dp ha b))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro m _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro n _
  exact markOr (fun h => h.2.imp_right fun u => ⟨h.1,u⟩)

theorem smallBillAnti (D N : ℕ) {S T : ℝ} (p : 0 < S) (e : S ≤ T) :
    smallBill D N T ≤ smallBill D N S := by
  unfold smallBill
  exact add_le_add le_rfl (add_le_add (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left (sq_nonneg _) p e) (by positivity)) le_rfl)

theorem allBillAnti (N : ℕ) {S T : ℝ} (p : 0 < S) (e : S ≤ T) :
    allBill N T ≤ allBill N S :=
  mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) p e) le_rfl) (Nat.cast_nonneg _)

#print axioms allPairs
#print axioms largePairs
#print axioms smallPairs
end Gap287.G41.Double
