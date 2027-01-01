import G41TiltModel

/-! Split one local average into the simultaneous blank and one case per
available root. In the latter cases the two rows see the same root. -/
noncomputable section
namespace Gap287.G41.Tilt
open Finset Local
set_option maxHeartbeats 2400000

variable {k p : ℕ} {E : Finset ℕ}

private def flag (a : Option (Fin k)) (q : ℕ) : ℝ :=
  match a with
  | none => 0
  | some i => if i.val = q then 1 else 0

def atRoot (E : Finset ℕ) (p q : ℕ) (a : Option (Fin k)) :=
  factor p a - flag (active E a) q

private lemma same (a b : Option (Fin k)) (q : ℕ) :
    flag a q * flag b q = if a = b then flag a q else 0 := by
  cases a <;> cases b
  · simp [flag]
  · simp [flag]
  · simp [flag]
  rename_i i j
  by_cases e : i = j
  · subst j
    simp [flag]
  by_cases h : i.val = q
  · have n : j.val ≠ q := fun b => e (Fin.ext (h.trans b.symm))
    simp [flag,n,e]
  simp [flag,h]

private lemma one (ec : E.card = 2) (pp : 2 < p) (a : Option (Fin k)) :
    ∑ q ∈ range k \ E, flag (active E a) q = ((p:ℝ)-2) * root E p a := by
  have pos : (2:ℝ) < p := by exact_mod_cast pp
  cases a with
  | none => simp [flag,root,active]
  | some i =>
    by_cases m : i.val ∈ E
    · simp [flag,root,active,m]
    simp [flag,root,active,m,ec,mem_sdiff,mem_range,i.isLt,
      mul_inv_cancel₀ (sub_pos.mpr pos).ne']

theorem localSplit (sub : E ⊆ range k) (ec : E.card = 2) (kp : k < p)
    (a b : Option (Fin k)) :
    ((p:ℝ)-2) * joint E p a b =
      ((p:ℝ)-k) * (factor p a * factor p b) +
        ∑ q ∈ range k \ E, atRoot E p q a * atRoot E p q b := by
  have k2 : 2 ≤ k := by simpa only [ec,card_range] using card_le_card sub
  have pp := k2.trans_lt kp
  let d := (p:ℝ)-2
  let f := fun c : Option (Fin k) => flag (active E c)
  have pair : (∑ q ∈ range k \ E, f a q * f b q) =
      d * (if active E a = active E b then root E p a else 0) := by
    simp only [f,same]
    split
    · exact one ec pp a
    simp
  have expand (q : ℕ) : atRoot E p q a * atRoot E p q b =
      factor p a * factor p b - factor p a * f b q - f a q * factor p b + f a q * f b q := by
    unfold atRoot f
    ring
  rw [sum_congr rfl (fun q _ => expand q),sum_add_distrib,sum_sub_distrib,
    sum_sub_distrib,pair,sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,ec,card_range,
    Nat.cast_sub k2,Nat.cast_ofNat,← mul_sum,← sum_mul,joint]
  simp only [f,one ec pp,d]
  ring

#print axioms localSplit
end Gap287.G41.Tilt
