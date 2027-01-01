import G41DoubleCount

/-! Finite sum facts for charging multiplicities. The q-averaged character
estimate should be paid only once for each pair of moving moduli. -/
noncomputable section
namespace Gap287.G41.Double
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

variable {I J : Type*}

theorem sumCap {T : Finset I} {x : I → ℝ} {A K : ℝ}
    (tc : (T.card:ℝ) ≤ K) (ap : 0 ≤ A) (h : ∀ i ∈ T, x i ≤ A) :
    (∑ i ∈ T, x i) ≤ K*A := by
  exact (sum_le_sum (g:=fun _ => A) h).trans (by
    rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right tc ap)

theorem sumFibres {T : Finset I} (U : Finset J) (f : I → J) (a : J → ℝ)
    (p : ∀ j ∈ U, 0 ≤ a j) {K : ℝ} (mult : ∀ j ∈ U, (∑ i ∈ T, mark (f i = j)) ≤ K) :
    (∑ i ∈ T, if f i ∈ U then a (f i) else 0) ≤ K * ∑ j ∈ U, a j := by
  have e (i : I) : (if f i ∈ U then a (f i) else 0) =
      ∑ j ∈ U, mark (f i = j) * a j := by simp [mark,ite_mul]
  simp_rw [e]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (mult j hj) (p j hj)

theorem sumMapped {T : Finset I} (U : Finset J) (f : I → J) (a : J → ℝ)
    (mem : ∀ i ∈ T, f i ∈ U) (p : ∀ j ∈ U, 0 ≤ a j) {K : ℝ}
    (mult : ∀ j ∈ U, (∑ i ∈ T, mark (f i = j)) ≤ K) :
    (∑ i ∈ T, a (f i)) ≤ K * ∑ j ∈ U, a j := by
  apply le_trans _ (sumFibres U f a p mult)
  exact sum_le_sum fun i hi => le_of_eq (ite_eq_left (mem i hi)).symm

theorem sumWeights {T : Finset I} (U : Finset J) (f : I → J) (a : J → ℝ)
    {x : I → ℝ} (p : ∀ j ∈ U, 0 ≤ a j) {K : ℝ}
    (mult : ∀ j ∈ U, (∑ i ∈ T, mark (f i = j)) ≤ K)
    (h : ∀ i ∈ T, x i ≤ if f i ∈ U then a (f i) else 0) :
    (∑ i ∈ T, x i) ≤ K * ∑ j ∈ U, a j :=
  (sum_le_sum h).trans (sumFibres U f a p mult)

theorem sumMultiples {T : Finset I} (f : I → ℕ) (d : ℕ) (dp : 0 < d)
    {R : ℕ} (r : ∀ i ∈ T, f i ∈ Icc 1 R) {K : ℝ} (kp : 0 ≤ K)
    (mult : ∀ j ∈ Icc 1 R, (∑ i ∈ T, mark (f i = j)) ≤ K) :
    (∑ i ∈ T, mark (d ∣ f i)) ≤ K * ((R:ℝ)/d) :=
  (sumMapped _ f (fun j => mark (d ∣ j)) r (fun _ _ => mark0 _) mult).trans
    (mul_le_mul_of_nonneg_left (multiples R d dp) kp)

theorem gcdCharge {T : Finset I} (f : I → ℕ) (D R : ℕ) (K : ℝ) (a : ℕ → ℝ)
    (r : ∀ i ∈ T, f i ∈ Icc 1 R) (p : ∀ d ∈ Ioc D R, 0 ≤ a d)
    (z : ∀ d ∈ Ioc D R, (∑ i ∈ T, mark (d ∣ f i)) ≤ K * ((R:ℝ)/d)) :
    (∑ i ∈ T, ∑ j ∈ T,
      if D < Nat.gcd (f i) (f j) then a (Nat.gcd (f i) (f j)) else 0)
      ≤ ∑ d ∈ Ioc D R, a d * (K * ((R:ℝ)/d))^2 := by
  let b (d : ℕ) (i : I) := mark (d ∣ f i)
  have bp (d : ℕ) (i : I) : 0 ≤ b d i := mark0 _
  calc
    _ ≤ ∑ i ∈ T, ∑ j ∈ T, ∑ d ∈ Ioc D R, a d * b d i * b d j := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j _
      have v (d : ℕ) (hd : d ∈ Ioc D R) : 0 ≤ a d * b d i * b d j :=
        mul_nonneg (mul_nonneg (p d hd) (bp d _)) (bp d _)
      split
      · rename_i h
        have g : Nat.gcd (f i) (f j) ∈ Ioc D R := mem_Ioc.mpr ⟨h,
          (Nat.gcd_le_left _ (mem_Icc.mp (r i hi)).1).trans (mem_Icc.mp (r i hi)).2⟩
        apply le_trans _ (single_le_sum (f:=fun d => a d * b d i * b d j) v g)
        simp [b,mark,Nat.gcd_dvd_left,Nat.gcd_dvd_right]
      exact sum_nonneg v
    _ = ∑ d ∈ Ioc D R, a d * (∑ i ∈ T, b d i)^2 := by
      simp_rw [pow_two,sum_mul_sum,mul_sum,← mul_assoc]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sum_nonneg fun _ _ => bp d _) (z d hd) _) (p d hd)

theorem gcdSum {T : Finset I} (f : I → ℕ) {R : ℕ} (r : ∀ i ∈ T, f i ∈ Icc 1 R)
    {K : ℝ} (kp : 0 ≤ K)
    (mult : ∀ j ∈ Icc 1 R, (∑ i ∈ T, mark (f i = j)) ≤ K) :
    (∑ i ∈ T, ∑ j ∈ T, (Nat.gcd (f i) (f j):ℝ)) ≤
      (K*R)^2 * (1+Real.log R) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonicPart 0 R) (sq_nonneg (K*R)))
  rw [mul_sum]
  apply le_trans _ (sum_le_sum (f:=fun d : ℕ => (d:ℝ) * (K * ((R:ℝ)/d))^2)
    (fun d hd => le_of_eq (show (d:ℝ) * (K * ((R:ℝ)/d))^2 = (K*R)^2 * (d:ℝ)⁻¹ by
      have dp : (d:ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hd).1.ne'
      field_simp)))
  apply le_trans _ (gcdCharge f 0 R K (fun d => (d:ℝ)) r (fun _ _ => by positivity)
    (fun d hd => sumMultiples f d (mem_Ioc.mp hd).1 r kp mult))
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j _
  rw [ite_eq_left (Nat.gcd_pos_of_pos_left _ (mem_Icc.mp (r i hi)).1)]

theorem gcdTail {T : Finset I} (f : I → ℕ) {R D : ℕ} (dp : 0 < D)
    (r : ∀ i ∈ T, f i ∈ Icc 1 R) {K : ℝ} (kp : 0 ≤ K)
    (mult : ∀ j ∈ Icc 1 R, (∑ i ∈ T, mark (f i = j)) ≤ K) :
    (∑ i ∈ T, ∑ j ∈ T, mark (D < Nat.gcd (f i) (f j))) ≤ (K*R)^2 / D := by
  rw [div_eq_mul_inv]
  apply le_trans _ (mul_le_mul_of_nonneg_left (reciprocal D R dp) (sq_nonneg (K*R)))
  rw [mul_sum]
  apply le_trans _ (sum_le_sum (f:=fun d : ℕ => (1:ℝ) * (K * ((R:ℝ)/d))^2)
    (fun d _ => le_of_eq (show (1:ℝ) * (K * ((R:ℝ)/d))^2 = (K*R)^2 * ((d:ℝ)^2)⁻¹ by
      simp only [div_eq_mul_inv,mul_pow,inv_pow]; ring)))
  apply le_trans _ (gcdCharge f D R K (fun _ => 1) r (fun _ _ => zero_le_one)
    (fun d hd => sumMultiples f d (dp.trans (mem_Ioc.mp hd).1) r kp mult))
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases h : D < Nat.gcd (f i) (f j) <;> simp [mark,h]

#print axioms gcdSum
#print axioms gcdTail
end Gap287.G41.Double
