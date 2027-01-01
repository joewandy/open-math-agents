import G41ClassicalBins
import Mathlib.Data.List.FinRange

/-! Masks on individual positions, fixed before projection.
The short product always goes into the second ordinary bin or
the outside part of the remaining signed bin. -/
noncomputable section
namespace Gap287.G41.Slot
open Real Finset
open scoped Classical
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

inductive Role where
  | share
  | both
  | once
  | outside
  deriving Fintype, DecidableEq

def Role.common (r : Role) := decide (r = .share)
def Role.rest (r : Role) := !r.common
def Role.left (r : Role) := decide (r = .both ∨ r = .once)
def Role.right (r : Role) := decide (r = .both)

structure Cut (m l : ℕ) where
  flag : Pos m l → Bool

structure Deal (m l : ℕ) where
  role : Pos m l → Role

variable {m l : ℕ} {ι : Type} {p : Pos m l → ℕ} (C : Cut m l) (D : Deal m l)

def Cut.rows := (slots m l).filter C.flag
def Cut.cols := Pos.short :: (slots m l).filter (fun i => !C.flag i)
def Cut.i (p : Pos m l → ℕ) := value p C.rows
def Cut.c (p : Pos m l → ℕ) := value p C.cols

def Deal.common := (slots m l).filter (Role.common ∘ D.role)
def Deal.other := (slots m l).filter (Role.rest ∘ D.role)
def Deal.shared := Pos.shared :: D.common
def Deal.rest := Pos.extra :: Pos.short :: D.other
def Deal.left := (slots m l).filter (Role.left ∘ D.role)
def Deal.right := (slots m l).filter (Role.right ∘ D.role)

def Deal.S (p : Pos m l → ℕ) := value p D.shared
def Deal.R (p : Pos m l → ℕ) := value p D.rest
def Deal.A₁ (p : Pos m l → ℕ) := value p D.left
def Deal.A₂ (p : Pos m l → ℕ) := value p D.right

theorem Deal.mem_left (i : Pos m l) :
    i ∈ D.left ↔ i ∈ slots m l ∧ (D.role i = .both ∨ D.role i = .once) := by
  simp only [Deal.left,List.mem_filter,Function.comp_apply,Role.left,decide_eq_true_eq]

theorem Deal.mem_right (i : Pos m l) :
    i ∈ D.right ↔ i ∈ slots m l ∧ D.role i = .both := by
  simp only [Deal.right,List.mem_filter,Function.comp_apply,Role.right,decide_eq_true_eq]

theorem slots_nodup (m l : ℕ) : (slots m l).Nodup := by
  rw [slots,List.nodup_append',marks,longs,List.nodup_ofFn,List.nodup_ofFn]
  refine ⟨fun _ _ e => Pos.mark.inj e,fun _ _ e => Pos.long.inj e,?_⟩
  intro i hi hj
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hi
  obtain ⟨b,e⟩ := List.mem_ofFn.mp hj
  contradiction

theorem slots_mem (i : Pos m l) :
    i ∈ slots m l ↔ i ≠ .shared ∧ i ≠ .extra ∧ i ≠ .short := by
  cases i <;> simp [slots,marks,longs,List.mem_ofFn]

theorem all_mem (i : Pos m l) : i ∈ all m l := by
  cases i <;> simp [all,slots_mem]

theorem all_nodup (m l : ℕ) : (all m l).Nodup := by
  rw [all,List.nodup_append']
  exact ⟨by simp,slots_nodup _ _,by
    intro i hi hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> simp [slots_mem] at hj⟩

theorem pos_card (m l : ℕ) : Fintype.card (Pos m l) = m+l+3 := by
  have h : (all m l).toFinset = univ := by
    ext i
    simp [all_mem]
  rw [← card_univ,h.symm,List.toFinset_card_of_nodup (all_nodup m l)]
  simp only [all,List.length_append,slots_length,List.length_cons,List.length_nil]
  omega

theorem partition (p : ι → ℕ) (xs : List ι) (f : ι → Bool) :
    value p (xs.filter f) * value p (xs.filter fun i => !f i) = value p xs := by
  induction xs with
  | nil => simp [value]
  | cons i xs ih =>
    cases e : f i <;> simp only [List.filter_cons,e,↓reduceIte,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,value_cons] <;> rw [← ih] <;> ring

theorem Cut.product (p : Pos m l → ℕ) :
    C.i p * C.c p = p .short * (late p).prod * (primes p).prod := by
  rw [Cut.i,Cut.c,Cut.cols,value_cons,Cut.rows,mul_left_comm,partition]
  simp only [value,slots,List.map_append,List.prod_append,late,primes]
  ring

theorem Cut.total (p : Pos m l → ℕ) :
    p .shared * p .extra * C.i p * C.c p = whole p := by
  rw [mul_assoc,C.product,whole_eq]
  ring

theorem Deal.product (p : Pos m l → ℕ) :
    value p D.common * value p D.other = (late p).prod * (primes p).prod := by
  rw [Deal.common,Deal.other]
  change value p ((slots m l).filter (Role.common ∘ D.role)) *
      value p ((slots m l).filter (fun i => !(Role.common ∘ D.role) i)) = _
  rw [partition]
  simp only [value,slots,List.map_append,List.prod_append,late,primes]
  exact mul_comm _ _

theorem Deal.total (p : Pos m l → ℕ) : D.S p * D.R p = whole p := by
  rw [Deal.S,Deal.R,Deal.shared,Deal.rest,value_cons,value_cons,value_cons,whole_eq]
  calc
    _ = p .shared * p .extra * p .short * (value p D.common * value p D.other) := by ring
    _ = _ := by rw [D.product];ring

theorem Deal.order (hp : ∀ i, 0 < p i) : D.A₂ p ≤ D.A₁ p := by
  rw [Deal.A₁,Deal.A₂,Deal.left,Deal.right]
  generalize slots m l = xs
  induction xs with
  | nil => exact le_rfl
  | cons i xs ih =>
    cases e : D.role i <;>
      simp only [List.filter_cons,Function.comp_apply,e,Role.right,Role.left,decide_eq_true_eq,
        reduceCtorEq,false_or,true_or,or_true,↓reduceIte,value_cons]
    · exact ih
    · exact Nat.mul_le_mul_left _ ih
    · exact ih.trans (Nat.le_mul_of_pos_left _ (hp i))
    · exact ih

#print axioms pos_card
#print axioms Cut.total
#print axioms Deal.total
#print axioms Deal.order
end Gap287.G41.Slot
end
