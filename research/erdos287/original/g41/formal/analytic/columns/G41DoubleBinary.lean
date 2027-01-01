import Erdos287.DivisorTuples

/-! Binary thresholds on a single labelled event set. Equal prefixes are
recovered by a shared sign average. This adapts the matching-label
argument in G41HBWindow to complex event weights. -/
noncomputable section
namespace Gap287.G41.Double
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

open scoped symmDiff
namespace Stages
universe u
variable {T : Type u} {S : Finset T} {f g : T → ℕ} {b : ℝ} {z : T → ℂ}

def sign (S : Finset ℕ) (k : ℕ) : ℂ := if k ∈ S then 1 else -1

theorem signNorm (S : Finset ℕ) (k : ℕ) : ‖sign S k‖ = 1 := by
  unfold sign
  split <;> norm_num

theorem equal {A : Finset ℕ} {k : ℕ} (hk : k ∈ A) (l : ℕ) :
    (∑ C ∈ A.powerset, sign C k * sign C l) =
      if k = l then (A.powerset.card:ℂ) else 0 := by
  by_cases h : k = l
  · subst l
    have sq (C : Finset ℕ) : sign C k * sign C k = 1 := by
      unfold sign
      split <;> norm_num
    simp [sq]
  rw [ite_eq_right h]
  have flip (C : Finset ℕ) : k ∈ C ∆ {k} ↔ k ∉ C := by simp [mem_symmDiff]
  have same (C : Finset ℕ) : l ∈ C ∆ {k} ↔ l ∈ C := by simp [mem_symmDiff,Ne.symm h]
  apply sum_involution (fun C _ => C ∆ {k})
  · intro C _
    simp only [sign,flip,same,ite_not]
    split <;> ring
  · intro C _ _ e
    have d := flip C
    rw [e] at d
    by_cases a : k ∈ C
    · exact (d.mp a) a
    exact a (d.mpr a)
  · intro C _
    rw [symmDiff_assoc,symmDiff_self,symmDiff_bot]
  intro C hc
  exact mem_powerset.mpr (symmDiff_subset_union.trans
    (union_subset (mem_powerset.mp hc) (singleton_subset_iff.mpr hk)))

def UnitMask (l : ℕ → ℂ) : Prop := ∀ i, ‖l i‖ ≤ 1

def Masked (S : Finset T) (f g : T → ℕ) (z : T → ℂ) (b : ℝ) : Prop :=
  ∀ l r : ℕ → ℂ, UnitMask l → UnitMask r →
    ‖∑ t ∈ S, l (f t) * r (g t) * z t‖ ≤ b

theorem tagged (h : Masked S f g z b) (p q : ℕ → ℕ) {l r : ℕ → ℂ}
    (lp : UnitMask l) (rp : UnitMask r) :
    ‖∑ t ∈ S, if p (f t) = q (g t) then l (f t)*r (g t)*z t else 0‖ ≤ b := by
  let A := S.image (p ∘ f)
  let F (C : Finset ℕ) (t : T) :=
    (l (f t)*sign C (p (f t))) * (r (g t)*sign C (q (g t))) * z t
  have e : (A.powerset.card:ℂ) *
      (∑ t ∈ S, if p (f t) = q (g t) then l (f t)*r (g t)*z t else 0) =
        ∑ C ∈ A.powerset, ∑ t ∈ S, F C t := by
    rw [mul_sum,sum_comm (s:=A.powerset)]
    apply sum_congr rfl
    intro t ht
    have m : p (f t) ∈ A := mem_image_of_mem (p ∘ f) ht
    calc
      _ = (∑ C ∈ A.powerset, sign C (p (f t))*sign C (q (g t))) *
        (l (f t)*r (g t)*z t) := by
        rw [equal m]
        split <;> simp
      _ = _ := by
        rw [sum_mul]
        exact sum_congr rfl fun C _ => by unfold F; ring
  have c : (0:ℝ) < A.powerset.card := by
    rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    positivity
  apply le_of_mul_le_mul_left _ c
  conv_lhs => rw [← Complex.norm_natCast,← norm_mul,e]
  apply (norm_sum_le _ _).trans
  have each (C : Finset ℕ) (_ : C ∈ A.powerset) : ‖∑ t ∈ S, F C t‖ ≤ b :=
    h (fun i => l i * sign C (p i)) (fun i => r i * sign C (q i))
      (fun i => by rw [norm_mul,signNorm,mul_one]; exact lp i)
      (fun i => by rw [norm_mul,signNorm,mul_one]; exact rp i)
  exact (sum_le_sum each).trans_eq (by rw [sum_const,nsmul_eq_mul])


theorem digit (x y : ℕ) (v : ℂ) :
    (if x < y then v else 0) = (if x/2 < y/2 then v else 0) +
    (if x/2 = y/2 then
      (if x%2 = 0 then (1:ℂ) else 0)*(if y%2 = 1 then (1:ℂ) else 0)*v
      else 0) := by
  split_ifs <;> first | omega | ring

theorem ranked (h : Masked S f g z b) (d : ℕ) (p q : ℕ → ℕ)
    (hq : ∀ i ∈ S, q (g i) < 2^d) :
    ‖∑ i ∈ S, if p (f i) < q (g i) then z i else 0‖ ≤ d*b := by
  induction d generalizing p q with
  | zero =>
    have e : (∑ i ∈ S, if p (f i) < q (g i) then z i else 0) = 0 := by
      apply sum_eq_zero
      intro i hi
      have a := hq i hi
      rw [pow_zero] at a
      exact ite_eq_right (by omega)
    rw [e,norm_zero,Nat.cast_zero,zero_mul]
  | succ d ih =>
    have l := ih (fun i => p i / 2) (fun i => q i / 2) (fun i hi => by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      simpa only [pow_succ] using hq i hi)
    have r := tagged h (fun i => p i / 2) (fun i => q i / 2)
      (l:=fun i => if p i % 2 = 0 then 1 else 0)
      (r:=fun i => if q i % 2 = 1 then 1 else 0)
      (fun _ => by dsimp only; split <;> norm_num) (fun _ => by dsimp only; split <;> norm_num)
    have e (i : T) := digit (p (f i)) (q (g i)) (z i)
    simp_rw [e,sum_add_distrib]
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add l r)

theorem threshold (h : Masked S f g z b) (gp : ∀ i ∈ S, 0 < g i)
    {N d : ℕ} (nd : N+1 < 2^d) :
    ‖∑ i ∈ S, if f i * g i ≤ N then z i else 0‖ ≤ d*b := by
  have a := ranked h d id (fun x => N/x+1)
    (fun i _ => (Nat.add_le_add_right (Nat.div_le_self N (g i)) 1).trans_lt nd)
  apply le_trans _ a
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro i hi
  simp only [id_eq,Nat.lt_add_one_iff,Nat.le_div_iff_mul_le (gp i hi)]

#print axioms tagged
#print axioms ranked
#print axioms threshold
end Stages
end Gap287.G41.Double
