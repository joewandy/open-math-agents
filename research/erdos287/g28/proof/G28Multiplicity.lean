import G28Census
import G28Gap

/-! Convert pair counts to distinct exact maxima at every scale. -/

namespace Gap287.G28
open Finset G27
open scoped Classical

private theorem compare_base {K L p q e f : ℕ} (a : RowLoss K p) (b : RowLoss L q)
    (he : 0 < e) (eq : K*p^e = L*q^f) : p ≤ q := by
  have dv : p ∣ L*q^f := eq ▸ dvd_mul_of_dvd_right (dvd_pow_self p he.ne') K
  rcases a.prime.dvd_mul.mp dv with h|h
  · exact ((Nat.le_of_dvd b.pos h).trans b.cut.le)
  · exact Nat.le_of_dvd b.prime.pos (a.prime.dvd_of_dvd_pow h)

private theorem compare_power {K L p e f : ℕ} (a : RowLoss K p) (b : RowLoss L p)
    (eq : K*p^e = L*p^f) : f ≤ e := by
  by_contra! h
  have dv : p^(e+1) ∣ K*p^e := eq.symm ▸ dvd_mul_of_dvd_right (pow_dvd_pow p h) L
  rw [pow_succ'] at dv
  obtain ⟨d,hd⟩ := dv
  have hK : K = p*d := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos b.prime.pos e)
    rw [hd]
    ring
  exact a.cut.not_ge (Nat.le_of_dvd a.pos ⟨d,hK⟩)

theorem unique {K L p q e f : ℕ} (a : RowLoss K p) (b : RowLoss L q)
    (he : 0 < e) (hf : 0 < f) (eq : K*p^e = L*q^f) :
    p = q ∧ K = L ∧ e = f := by
  have hp := le_antisymm (compare_base a b he eq) (compare_base b a hf eq.symm)
  subst q
  have h := le_antisymm (compare_power b a eq.symm) (compare_power a b eq)
  subst f
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (pow_pos a.prime.pos e) eq,rfl⟩

noncomputable def catalog (N : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Icc 1 N).sigma labels

private theorem size (N : ℕ) : #(catalog N) = ∑ p ∈ Icc 1 N, #(labels p) := by
  rw [catalog,card_sigma]

private theorem facts {N : ℕ} {a : Σ _ : ℕ, ℕ} (ha : a ∈ catalog N) :
    a.1 ≤ N ∧ 16 ≤ a.2 ∧ a.2 ≤ 24 ∧ RowLoss a.2 a.1 := by
  rw [catalog,mem_sigma] at ha
  obtain ⟨p,k⟩ := ha
  obtain ⟨rangeK,ok⟩ := mem_filter.mp k
  exact ⟨(mem_Icc.mp p).2,(mem_Icc.mp rangeK).1,(mem_Icc.mp rangeK).2,ok⟩

private theorem locate {X : ℕ} (N : ℕ) (lower : 24 < X) (a : ↥(catalog N)) :
    ∃ i : ℕ, 0 < i ∧ X ≤ a.val.2*a.val.1^i ∧ a.val.2*a.val.1^i < N*X := by
  obtain ⟨small,_,k24,loss⟩ := facts a.property
  have ok : ∃ i : ℕ, X ≤ a.val.2*a.val.1^i :=
    ⟨X,(Nat.lt_pow_self loss.prime.one_lt).le.trans (Nat.le_mul_of_pos_left _ loss.pos)⟩
  let i := Nat.find ok
  have hi : X ≤ a.val.2*a.val.1^i := Nat.find_spec ok
  have pos : 0 < i := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,pow_zero,mul_one] at hi
    omega
  refine ⟨i,pos,hi,?_⟩
  have hprev : a.val.2*a.val.1^(i-1) < X := lt_of_not_ge
    (Nat.find_min ok (show i-1 < i by omega))
  calc
    _ = a.val.1*(a.val.2*a.val.1^(i-1)) := by
      conv => lhs; rw [show i = i-1+1 by omega,pow_succ]
      ring
    _ < a.val.1*X := Nat.mul_lt_mul_of_pos_left hprev loss.prime.pos
    _ ≤ _ := Nat.mul_le_mul_right _ small

set_option exponentiation.threshold 20000 in
theorem many (X : ℕ) (big : 2^17000 ≤ X) :
    ∃ A : Finset ℕ, #A = 7997 ∧ ∀ M ∈ A, X ≤ M ∧ M < 65536*X ∧ site M ∧
      (∃ S, fixedUnit M S) ∧
      ∀ (S : Finset ℕ) (m : ℕ), 0 < m → m ∈ S → M ∈ S →
        (∀ n ∈ S, m ≤ n ∧ n ≤ M) → mass S = 1 →
          489*M < 100000 * #(holes S m M) := by
  have lower : 24 < X := lt_of_lt_of_le
    (by decide : 24 < (2:ℕ)^5) ((Nat.pow_le_pow_right (by decide) (by decide : 5 ≤ 17000)).trans big)
  have how := census.1
  generalize hN : (65536:ℕ) = N at how ⊢
  choose e he le lt using locate N lower
  let v (a : ↥(catalog N)) := a.val.2*a.val.1^e a
  have inj : Function.Injective v := by
    intro a b eq
    obtain ⟨ab,kl,_⟩ := unique (facts a.property).2.2.2 (facts b.property).2.2.2 (he a) (he b) eq
    exact Subtype.ext (Sigma.ext ab (heq_of_eq kl))
  refine ⟨(catalog N).attach.image v,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_attach,size]
    exact how
  · intro M hm
    obtain ⟨a,_,rfl⟩ := mem_image.mp hm
    obtain ⟨_,k16,k24,loss⟩ := facts a.property
    have s : site (v a) := ⟨_,_,_,k16,k24,loss,he a,rfl⟩
    exact ⟨le a,lt a,s,site_attained s (big.trans (le a)),fun _ _ => site_cost s⟩

#print axioms unique
#print axioms many
end Gap287.G28
