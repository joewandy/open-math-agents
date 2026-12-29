import LocalRange
import Exclusion

/-!
Read the mandatory bits of the two ordinary rows without assuming
that a whole mask can be reconstructed from its reciprocal sum.
-/
namespace Gap287.G24.Cuts
open Finset

abbrev A : ℕ := 456597589
abbrev M : ℕ := 1390679554
abbrev p : ℕ := 65228227
abbrev q : ℕ := 63212707
abbrev r : ℕ := 1043651633
abbrev s : ℕ := 884977897
abbrev c : ℕ := 913195177
abbrev D : ℕ := 232792560

def value (J : Finset ℕ) : ℕ := ∑ j ∈ J, D/j
def row (t u v : ℕ) (W : Finset ℕ) : Finset ℕ := (Icc u v).filter (fun i => t*i ∈ W)
def Pass (t u v : ℕ) (W : Finset ℕ) : Prop := t ∣ value (row t u v W)
def Four (W : Finset ℕ) : Prop :=
  Pass p 7 21 W ∧ Pass q 8 22 W ∧ Pass r 1 1 W ∧ Pass s 1 1 W

set_option maxHeartbeats 0
set_option maxRecDepth 100000

variable {J U V W : Finset ℕ} {d t u v j : ℕ}

theorem read (sub : J ⊆ U) (clear : ∀ i ∈ U, i ∉ V → d ∣ D/i) :
    value J % d = value (J ∩ V) % d := by
  have a : d ∣ value (J \ (J ∩ V)) := by
    apply dvd_sum
    intro i hi
    obtain ⟨m,n⟩ := mem_sdiff.mp hi
    exact clear i (sub m) (fun hv => n (mem_inter.mpr ⟨m,hv⟩))
  have b : value (J \ (J ∩ V)) + value (J ∩ V) = value J :=
    sum_sdiff (inter_subset_left (s₂ := V))
  rw [← b, Nat.add_mod, Nat.mod_eq_zero_of_dvd a, zero_add, Nat.mod_mod]

theorem quotient (sub : J ⊆ U) (total : value U < 5*t)
    (clear : ∀ i ∈ U, i ∉ ({13} : Finset ℕ) → 13 ∣ D/i)
    (small : ∀ i ∈ U, 0 < D/i)
    (test : ∀ L ∈ ({13} : Finset ℕ).powerset, ∀ a ∈ Icc 1 4,
      value L % 13 = (t*a)%13 → a = 3)
    (nonempty : J.Nonempty) (pass : t ∣ value J) : value J = t*3 := by
  obtain ⟨a,ha⟩ := pass
  have pos : 0 < value J := by
    obtain ⟨j,hj⟩ := nonempty
    exact (small j (sub hj)).trans_le (single_le_sum (f := fun i => D/i)
      (fun i _ => Nat.zero_le _) hj)
  have le : value J ≤ value U := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have m : a ∈ Icc 1 4 := by
    refine mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (ha ▸ pos : 0 < t*a),?_⟩
    by_contra! high
    exact (le.trans_lt total).not_ge (by rw [ha, Nat.mul_comm 5]; exact Nat.mul_le_mul_left t high)
  have h := test _ (mem_powerset.mpr inter_subset_right) a m ((read sub clear).symm.trans
    (congrArg (· % 13) ha))
  exact ha.trans (congrArg (t * ·) h)

theorem leftMask (sub : J ⊆ Icc 7 21) (nonempty : J.Nonempty) (pass : p ∣ value J) :
    7 ∈ J ∧ 14 ∉ J := by
  have a := quotient sub (by decide +kernel : value (Icc 7 21) < 5*p)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) nonempty pass
  let V : Finset ℕ := {7,14,21}
  have b := read (d := 7) (V := V) sub (by decide +kernel)
  have rule : ∀ L ∈ V.powerset, value L % 7 = (p*3)%7 → 7 ∈ L ∧ 14 ∉ L := by decide +kernel
  obtain ⟨x,y⟩ := rule (J ∩ V) (mem_powerset.mpr inter_subset_right)
    (b.symm.trans (congrArg (· % 7) a))
  exact ⟨(mem_inter.mp x).1,fun h => y (mem_inter.mpr ⟨h,by decide +kernel⟩)⟩

theorem rightMask (sub : J ⊆ Icc 8 22) (nonempty : J.Nonempty) (pass : q ∣ value J) :
    22 ∈ J := by
  have a := quotient sub (by decide +kernel : value (Icc 8 22) < 5*q)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) nonempty pass
  let V : Finset ℕ := {11,22}
  have b := read (d := 11) (V := V) sub (by decide +kernel)
  have rule : ∀ L ∈ V.powerset, value L % 11 = (q*3)%11 → 22 ∈ L := by decide +kernel
  exact (mem_inter.mp (rule (J ∩ V) (mem_powerset.mpr inter_subset_right)
    (b.symm.trans (congrArg (· % 11) a)))).1

theorem off (test : Pass t 1 1 W) (gt : D < t) : t ∉ W := by
  intro hit
  have eq : row t 1 1 W = {1} := by
    ext i
    simp only [row,mem_filter,mem_Icc,mem_singleton]
    constructor
    · rintro ⟨⟨a,b⟩,_⟩
      omega
    · rintro rfl
      simp [hit]
  unfold Pass at test
  rw [eq,value,sum_singleton,Nat.div_one] at test
  exact gt.not_ge (Nat.le_of_dvd (by decide) test)

#print axioms read
#print axioms quotient
#print axioms leftMask
#print axioms rightMask
#print axioms off
end Gap287.G24.Cuts
