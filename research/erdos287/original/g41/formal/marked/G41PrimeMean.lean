import G41RoundLocal
import G41Local

/-! At a tested label the congruence root is excluded. Over the remaining
residues the two row factors have exactly the conditional mean Local.joint. -/
noncomputable section
namespace Gap287.G41.Marked
open Finset Rounding
set_option maxHeartbeats 1400000

variable {k p : ℕ} {r : Fin k → ℕ} (j : Fin k)

def flag (r : Fin k → ℕ) (a : Option (Fin k)) (x : ℕ) : ℝ :=
  match a with
  | none => 0
  | some i => if x = r i then 1 else 0

theorem evaluate {x : ℕ} (ne : x ≠ r j) (a : Option (Fin k)) :
    value r p a x = Local.factor p a - flag r (Local.active {j.val} a) x := by
  cases a with
  | none => simp [value,Local.factor,Local.active,flag]
  | some i =>
    by_cases eq : i = j
    · subst i
      simp [value,Local.factor,Local.active,flag,ne]
    simp [value,Local.factor,Local.active,flag,Fin.val_inj,eq]

theorem firstMean (pp : p.Prime) (inj : Function.Injective r) (small : ∀ i, r i < p)
    (a : Option (Fin k)) :
    ∑ x ∈ (range p).erase (r j), flag r (Local.active {j.val} a) x =
      ((p:ℝ)-1)*Local.root {j.val} p a := by
  have pos : (1:ℝ) < p := by exact_mod_cast pp.one_lt
  cases a with
  | none => simp [Local.root,Local.active,flag]
  | some i =>
    by_cases eq : i = j
    · subst i
      simp [Local.root,Local.active,flag]
    simp [Local.root,Local.active,flag,Fin.val_inj,eq,mem_erase,small i,inj.eq_iff,
      mul_inv_cancel₀ (sub_pos.mpr pos).ne']

theorem flags (inj : Function.Injective r) (a b : Option (Fin k)) (x : ℕ) :
    flag r a x * flag r b x = if a = b then flag r a x else 0 := by
  cases a <;> cases b
  · simp [flag]
  · simp [flag]
  · simp [flag]
  rename_i i l
  by_cases e : i = l
  · subst l
    simp [flag]
  by_cases h : x = r i
  · have n : x ≠ r l := fun z => e (inj (h.symm.trans z))
    simp [flag,n,e]
  simp [flag,h]

theorem jointMean (pp : p.Prime) (inj : Function.Injective r) (small : ∀ i, r i < p)
    (a b : Option (Fin k)) :
    (∑ x ∈ (range p).erase (r j), value r p a x * value r p b x) / ((p:ℝ)-1) =
      Local.joint {j.val} p a b := by
  have pos : (1:ℝ) < p := by exact_mod_cast pp.one_lt
  let U := (range p).erase (r j)
  let f := fun c => flag r (Local.active {j.val} c)
  have card : (U.card:ℝ) = (p:ℝ)-1 := by
    rw [card_erase_of_mem (mem_range.mpr (small j)),card_range,Nat.cast_sub pp.pos,Nat.cast_one]
  have e (x : ℕ) (hx : x ∈ U) :
      value r p a x * value r p b x =
        Local.factor p a * Local.factor p b - Local.factor p a * f b x -
        f a x * Local.factor p b + f a x * f b x := by
    rw [evaluate j (mem_erase.mp hx).1,evaluate j (mem_erase.mp hx).1]
    unfold f
    ring
  have pair : (∑ x ∈ U, f a x * f b x) =
      ((p:ℝ)-1)*(if Local.active {j.val} a = Local.active {j.val} b
        then Local.root {j.val} p a else 0) := by
    simp only [f,flags inj]
    split
    · exact firstMean j pp inj small _
    simp
  rw [div_eq_iff (sub_pos.mpr pos).ne',sum_congr rfl e,sum_add_distrib,
    sum_sub_distrib,sum_sub_distrib,pair,sum_const,nsmul_eq_mul,card,← mul_sum,← sum_mul,
    Local.joint]
  simp only [f,U,firstMean j pp inj small]
  ring

#print axioms evaluate
#print axioms firstMean
#print axioms flags
#print axioms jointMean
end Gap287.G41.Marked
