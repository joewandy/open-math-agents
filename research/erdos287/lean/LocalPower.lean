import RenewCap

/-! Local exclusion for an arbitrary positive prime power, using the
exact cofactor row. The target is the witness in Sloan's finite H2
(sloan/Parent.lean). The subset argument extends the prime-only
scaling proof from sloan/finite/Reduction.lean. -/
namespace Gap287.G23.LocalPower
open Finset

def Excluded (M y : ℕ) : Prop :=
  ∃ p D : ℕ, Nat.Prime p ∧ p ∣ y ∧ p ∣ D ∧
    (∀ n ∈ Finset.Icc 2 M, n ∣ D) ∧
    (∀ n ∈ Finset.Icc 2 M, ¬ p ∣ n → p ∣ D / n) ∧
    ∀ W : Finset ℕ, W ⊆ Finset.Icc 2 M → (∀ n ∈ W, p ∣ n) →
      y ∈ W → ¬ p ∣ (∑ n ∈ W, D / n)

def unitPart (M p : ℕ) := ∏ n ∈ (Icc 1 M).filter (fun n => ¬ p ∣ n), n

variable {M y p K D g n C : ℕ}

theorem unit_free (M : ℕ) (hp : p.Prime) : ¬ p ∣ unitPart M p :=
  hp.coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mpr fun _ hn =>
    hp.coprime_iff_not_dvd.mpr (mem_filter.mp hn).2)

theorem unit_clears (hn : n ∈ Icc 1 M) (free : ¬ p ∣ n) : n ∣ unitPart M p :=
  dvd_prod_of_mem (fun n => n) (mem_filter.mpr ⟨hn,free⟩)

/-- Below the chosen power, clearing leaves at least one factor p. -/
theorem lower (hp : p.Prime) (hn : n ∈ Icc 1 M) (below : ¬ p^g ∣ n) :
    n*p ∣ p^g * unitPart M p := by
  induction g generalizing n with
  | zero => exact (below (by simp)).elim
  | succ g ih =>
    rw [pow_succ',mul_assoc]
    by_cases hit : p ∣ n
    · obtain ⟨m,rfl⟩ := hit
      obtain ⟨lo,hi⟩ := mem_Icc.mp hn
      have hm : m ∈ Icc 1 M :=
        mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left lo,(Nat.le_mul_of_pos_left _ hp.pos).trans hi⟩
      have small : ¬ p^g ∣ m := by
        intro dv
        apply below
        rw [pow_succ']
        exact mul_dvd_mul_left p dv
      rw [mul_assoc]
      exact mul_dvd_mul_left p (ih hm small)
    · rw [mul_comm n p]
      exact mul_dvd_mul_left p (dvd_mul_of_dvd_right (unit_clears hn hit) _)

theorem bounds (hp : p.Prime) (upper : M < (K+1)*p^g)
    (hn : n ∈ Icc 2 M) (dv : p^g ∣ n) : n/p^g ∈ Icc 1 K := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hn
  have pos := pow_pos hp.pos g
  exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) dv) pos,
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr (hi.trans_lt upper))⟩

theorem cofactor_safe (cap : RenewRow.Cap K D) (lp : K*D < p)
    (J : Finset ℕ) (sub : J ⊆ Icc 1 K) (some : J.Nonempty) :
    ¬ p ∣ ∑ j ∈ J, D/j := by
  have pos : 0 < ∑ j ∈ J, D/j := by
    refine sum_pos (fun j hj => ?_) some
    obtain ⟨lo,hi⟩ := mem_Icc.mp (sub hj)
    exact Nat.div_pos (Nat.le_of_dvd cap.pos (cap.clears j lo hi)) lo
  have le : (∑ j ∈ Icc 1 K, D/j) ≤ K*D := by
    calc
      _ ≤ ∑ _ ∈ Icc 1 K, D := sum_le_sum (fun _ _ => Nat.div_le_self _ _)
      _ = K*D := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul]
  exact Nat.not_dvd_of_pos_of_lt pos ((sum_le_sum_of_subset sub).trans_lt (le.trans_lt lp))


/-- Any nonzero-subset criterion on the exact cofactor indices suffices. -/
theorem top_of_subsets (hp : p.Prime) (hg : 0 < g) (upper : M < (K+1)*p^g)
    (dy : p^g ∣ y) (clear : ∀ j ∈ Icc 1 K, j ∣ D)
    (safe : ∀ J : Finset ℕ, J ⊆ Icc 1 K → J.Nonempty → ¬ p ∣ ∑ j ∈ J, D/j) :
    Excluded M y := by
  let C := unitPart M p
  let F := p^g * (C*D)
  have pg : p ∣ p^g := dvd_pow_self p hg.ne'
  have low {n : ℕ} (hn : n ∈ Icc 2 M) (below : ¬ p^g ∣ n) : n*p ∣ F := by
    have member : n ∈ Icc 1 M :=
      mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hn).1,(mem_Icc.mp hn).2⟩
    unfold F
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (lower hp member below) _
  have vanish {n : ℕ} (hn : n ∈ Icc 2 M) (below : ¬ p^g ∣ n) : p ∣ F/n :=
    Nat.dvd_div_of_mul_dvd (low hn below)
  refine ⟨p,F,hp,pg.trans dy,dvd_mul_of_dvd_left pg _,?_,?_,?_⟩
  · intro n hn
    by_cases dv : p^g ∣ n
    · have h := mul_dvd_mul_left (p^g) (dvd_mul_of_dvd_right
        (clear _ (bounds hp upper hn dv)) C)
      rwa [Nat.mul_div_cancel' dv] at h
    · exact (dvd_mul_right n p).trans (low hn dv)
  · exact fun _ hn miss => vanish hn (fun dv => miss (pg.trans dv))
  · intro W sub _ hy bad
    let T := W.filter (fun n => p^g ∣ n)
    have bottom : p ∣ ∑ n ∈ W.filter (fun n => ¬ p^g ∣ n), F/n := by
      exact dvd_sum fun _ hn =>
        vanish (sub (mem_filter.mp hn).1) (mem_filter.mp hn).2
    rw [← sum_filter_add_sum_filter_not W (fun n => p^g ∣ n)] at bad
    have hit : p ∣ ∑ n ∈ T, F/n := (Nat.dvd_add_iff_left bottom).mpr bad
    have div {n : ℕ} (hn : n ∈ T) : p^g ∣ n := (mem_filter.mp hn).2
    have co {n : ℕ} (hn : n ∈ T) : n / p^g ∈ Icc 1 K :=
      bounds hp upper (sub (mem_filter.mp hn).1) (div hn)
    let J := T.image (fun n => n / p^g)
    have small : J ⊆ Icc 1 K := by
      intro j hj
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
      exact co hn
    have nonempty : J.Nonempty :=
      ⟨y / p^g,mem_image_of_mem _ (show y ∈ T from mem_filter.mpr ⟨hy,dy⟩)⟩
    have inj : Set.InjOn (fun n => n / p^g) ↑T := by
      intro n hn m hm eq
      change n / p^g = m / p^g at eq
      rw [← Nat.div_mul_cancel (div hn),← Nat.div_mul_cancel (div hm),eq]
    have transform : (∑ n ∈ T, F/n) = C * ∑ j ∈ J, D/j := by
      unfold J
      rw [sum_image inj,mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [← Nat.mul_div_assoc C (clear _ (co hn))]
      exact (congrArg (fun z => F/z) (Nat.mul_div_cancel' (div hn)).symm).trans
        (Nat.mul_div_mul_left _ _ (pow_pos hp.pos g))
    rw [transform] at hit
    exact safe J small nonempty ((hp.dvd_mul.mp hit).resolve_left (unit_free M hp))

theorem top {M y p K D g : ℕ} (cap : RenewRow.Cap K D) (hp : p.Prime) (hg : 0 < g)
    (lp : K*D < p) (upper : M < (K+1)*p^g) (dy : p^g ∣ y) : Excluded M y :=
  top_of_subsets hp hg upper dy
    (fun j hj => cap.clears j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)
    (cofactor_safe cap lp)

#print axioms unit_free
#print axioms unit_clears
#print axioms lower
#print axioms bounds
#print axioms cofactor_safe
#print axioms top_of_subsets
#print axioms top
end Gap287.G23.LocalPower
