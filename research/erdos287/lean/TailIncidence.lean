import TailRows

/-! One expensive loss for each missing prime power. -/

noncomputable section
namespace Gap287.G23.Tail
open Finset Real
open scoped Classical

variable {N T : ℕ} {H B : ℝ} {A J : Finset ℕ} {z y : ℤ}

theorem price {D U : Finset ℕ} (hp : 0 < H)
    (assignment : ∀ d ∈ D, ∃ n ∈ U, d ∣ n ∧ 0 < n ∧ n ≤ N ∧
        (N:ℝ)/(2*H) < d) :
    (#D:ℝ) ≤ (#U:ℝ)*(2*H) := by
  have claim : ∀ d ∈ D, ∃ w : ℕ × ℕ,
      w ∈ U ×ˢ Icc 1 ⌊2*H⌋₊ ∧ w.1 = d*w.2 := by
    intro d hd
    obtain ⟨n,nu,⟨k,rfl⟩,pos,le,big⟩ := assignment d hd
    have p := Nat.pos_of_mul_pos_right pos
    have q := Nat.pos_of_mul_pos_left pos
    have lim := (div_lt_iff₀ (by positivity : (0:ℝ)<2*H)).mp big
    have less : (d:ℝ)*k < d*(2*H) := lt_of_le_of_lt (by exact_mod_cast le) lim
    have bnd := (mul_lt_mul_iff_right₀ (Nat.cast_pos (α:=ℝ) |>.mpr p)).mp less
    exact ⟨(d*k,k),mem_product.mpr ⟨nu,mem_Icc.mpr ⟨q,Nat.le_floor bnd.le⟩⟩,rfl⟩
  choose! f mem eq using claim
  have bound : #D ≤ #(U ×ˢ Icc 1 ⌊2*H⌋₊) := by
    apply card_le_card_of_injOn f (fun d h => mem d h)
    intro d hd e he ee
    have p := (mem_Icc.mp (mem_product.mp (mem e he)).2).1
    have v := eq d hd
    rw [ee,eq e he] at v
    exact (Nat.eq_of_mul_eq_mul_right p v).symm
  simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel] at bound
  refine le_trans (Nat.cast_le.mpr bound) ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)

theorem Frame.each (s : Frame N T H A J) (hp : 0 < H) (b : 2*B ≤ (N:ℝ)/(2*H))
    (nearby : ∀ d : ℕ, 2*B < d → (∀ j ∈ J, ∃ n ∈ A, d ∣ n ∧ j ∣ n ∧ near z B n) → (d:ℤ) ∣ y)
    (p : ℕ) (miss : p ∈ missing T y) :
    H^6 ≤ (#((bad A z B).filter fun n => p ∣ n):ℝ) * (2*H) := by
  have pp := (mem_filter.mp miss).1
  obtain ⟨D,lots,dvd⟩ := s.rows p pp
  refine le_trans lots (price (N:=N) hp ?_)
  intro d hd
  obtain ⟨pd,big,hits⟩ := dvd d hd
  have loss : ¬ ∀ j ∈ J, ∃ n ∈ A, d ∣ n ∧ j ∣ n ∧ near z B n := by
    intro h
    exact (mem_filter.mp miss).2 (pd.trans (Int.natCast_dvd.mp (nearby d (b.trans_lt big) h)))
  push Not at loss
  obtain ⟨j,hj,off⟩ := loss
  obtain ⟨n,na,dn,jn⟩ := hits j hj
  have pm := missing_prime miss
  have one : 1 ≤ Nat.log p T := Nat.le_log_of_pow_le pm.1.one_lt (by simpa using pm.2)
  have clip : p ∣ n := by
    simpa using ((pow_dvd_pow p one).trans (pd.trans dn))
  have nn := s.sizes n na
  exact ⟨n,mem_filter.mpr ⟨mem_filter.mpr ⟨na,off n na dn jn⟩,clip⟩,dn,nn.1,nn.2,big⟩

theorem shared {U P : Finset ℕ} (pr : ∀ p ∈ P, Nat.Prime p)
    (data : ∀ n ∈ U, 0 < n ∧ n ≤ N) :
    (∑ p ∈ P, (#(U.filter fun n => p ∣ n):ℝ)) ≤ (#U:ℝ)*(2*log N) := by
  have eq : (∑ p ∈ P, (#(U.filter fun n => p ∣ n):ℝ)) =
      ∑ n ∈ U, (#(P.filter fun p => p ∣ n):ℝ) := by
    simp only [← sum_boole, sum_comm (s:=P) (t:=U)]
  rw [eq, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun n hn => ?_
  have h := data n hn
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (omega_bound h.1 h.2)
  intro p hp
  exact Nat.mem_primeFactors.mpr ⟨pr p (mem_filter.mp hp).1,(mem_filter.mp hp).2,h.1.ne'⟩

theorem Frame.payment (s : Frame N T H A J) (hp : 1 ≤ H)
    (big : 2*log N ≤ H) (b : 2*B ≤ (N:ℝ)/(2*H))
    (nearby : ∀ d : ℕ, 2*B < d → (∀ j ∈ J, ∃ n ∈ A, d ∣ n ∧ j ∣ n ∧ near z B n) → (d:ℤ) ∣ y) :
    (#(missing T y):ℝ) * H^4/2 ≤ #(bad A z B) := by
  have hh : 0 < H := by linarith
  have data : ∀ n ∈ bad A z B, 0 < n ∧ n ≤ N :=
    fun n hn => s.sizes n (mem_filter.mp hn).1
  have hits := sum_le_sum (s.each hh b nearby)
  rw [sum_const, nsmul_eq_mul, ← sum_mul] at hits
  have l := shared (fun p h => (missing_prime (T:=T) (y:=y) h).1) data
  have c := hits.trans (mul_le_mul_of_nonneg_right
    (l.trans (mul_le_mul_of_nonneg_left big (by positivity))) (by positivity))
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2 * H^2 by positivity)
  convert c using 1 <;> ring

#print axioms price
#print axioms Frame.each
#print axioms shared
#print axioms Frame.payment
end Gap287.G23.Tail
end
