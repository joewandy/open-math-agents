import G41ClassicalMasks

/-! A projected tuple remembers only the indicated positions. Every
other coordinate is the neutral element. -/
noncomputable section
namespace Gap287.G41.Slot
open Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {m l : ℕ} {xs : List (Pos m l)} {i : Pos m l}

def trim (xs : List (Pos m l)) (p : Pos m l → ℕ) (i : Pos m l) :=
  if i ∈ xs then p i else 1

def project (A : Finset (Roots.Assignment × (Pos m l → ℕ))) (xs : List (Pos m l)) :=
  A.image fun t => trim xs t.2

def fee (w : Pos m l → ℕ → ℂ) (xs : List (Pos m l)) (p : Pos m l → ℕ) :=
  (xs.map fun i => w i (p i)).prod

theorem trim_in (p : Pos m l → ℕ) (hi : i ∈ xs) : trim xs p i = p i :=
  ite_eq_left hi

theorem trim_out (p : Pos m l → ℕ) (hi : i ∉ xs) : trim xs p i = 1 :=
  ite_eq_right hi

theorem trim_congr {p q : Pos m l → ℕ} (h : ∀ i ∈ xs, p i = q i) :
    trim xs p = trim xs q := by
  funext i
  by_cases e : i ∈ xs
  · rw [trim_in _ e,trim_in _ e,h _ e]
  rw [trim_out _ e,trim_out _ e]

theorem trim_twice (xs : List (Pos m l)) (p : Pos m l → ℕ) :
    trim xs (trim xs p) = trim xs p := trim_congr (fun _ h => trim_in _ h)

theorem trim_fixed {A : Finset (Roots.Assignment × (Pos m l → ℕ))} {p : Pos m l → ℕ}
    (h : p ∈ project A xs) : trim xs p = p := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  exact trim_twice _ _

theorem value_trim (xs : List (Pos m l)) (p : Pos m l → ℕ) :
    value (trim xs p) xs = value p xs :=
  congrArg List.prod (List.map_congr_left fun _ h => trim_in p h)

theorem fee_trim (w : Pos m l → ℕ → ℂ) (xs : List (Pos m l)) (p : Pos m l → ℕ) :
    fee w xs (trim xs p) = fee w xs p := by
  unfold fee
  exact congrArg List.prod (List.map_congr_left fun _ h => by rw [trim_in p h])

theorem fee_all (w : Pos m l → ℕ → ℂ) (p : Pos m l → ℕ) :
    fee w (all m l) p = ∏ i, w i (p i) := by
  have e : (all m l).toFinset = univ := by ext i; simp [all_mem]
  rw [fee,← List.prod_toFinset _ (all_nodup m l),e]

theorem fee_partition (w : Pos m l → ℕ → ℂ) (p : Pos m l → ℕ)
    (xs : List (Pos m l)) (f : Pos m l → Bool) :
    fee w (xs.filter f) p * fee w (xs.filter fun i => !f i) p = fee w xs p := by
  induction xs with
  | nil => simp [fee]
  | cons i xs ih =>
    cases e : f i <;> simp only [List.filter_cons,e,↓reduceIte,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,fee,List.map_cons,List.prod_cons] <;>
        unfold fee at ih <;> rw [← ih] <;> ring

theorem fee_le {w : Pos m l → ℕ → ℂ} (h : ∀ i a, ‖w i a‖ ≤ 1)
    (xs : List (Pos m l)) (p : Pos m l → ℕ) : ‖fee w xs p‖ ≤ 1 := by
  induction xs with
  | nil => simp [fee]
  | cons i xs ih =>
    rw [show fee w (i::xs) p = w i (p i) * fee w xs p by simp [fee],norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h _ _)).trans ih

#print axioms value_trim
#print axioms fee_trim
#print axioms fee_all
#print axioms fee_partition
#print axioms fee_le
end Gap287.G41.Slot
end
