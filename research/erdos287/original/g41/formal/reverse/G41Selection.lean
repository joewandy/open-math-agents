import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

/-! Sums over labelled choices of one or two slots. Repeated labels
occupy distinct slots throughout. -/
namespace Gap287.G41.Reverse
set_option maxHeartbeats 4000000
variable {α β : Type}

def takeOut : List α → List (α × List α)
  | [] => []
  | a::x => (a,x) :: (takeOut x).map (fun z => (z.1,a::z.2))

theorem extraction {x : List α} {z : α × List α} (h : z ∈ takeOut x) :
    (z.1::z.2).Perm x := by
  induction x generalizing z with
  | nil => simp [takeOut] at h
  | cons a x ih =>
    rw [takeOut] at h
    rcases List.mem_cons.mp h with rfl|m
    · exact List.Perm.refl _
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    exact (List.Perm.swap _ _ _).trans ((ih hy).cons _)

theorem extractionSize (x : List α) : (takeOut x).length = x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => simp only [takeOut,List.length_cons,List.length_map,ih]

noncomputable def pick (x : List α) (f : α → List α → ℝ) : ℝ :=
  ((takeOut x).map fun z => f z.1 z.2).sum

theorem pickNil (f : α → List α → ℝ) : pick [] f = 0 := rfl

theorem pickCons (a : α) (x : List α) (f : α → List α → ℝ) :
    pick (a::x) f = f a x + pick x (fun b y => f b (a::y)) := by
  simp only [pick,takeOut,List.map_cons,List.sum_cons,List.map_map,Function.comp_def]

theorem pickEq {x : List α} {f g : α → List α → ℝ}
    (h : ∀ a y, (a::y).Perm x → f a y = g a y) : pick x f = pick x g := by
  unfold pick
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun z hz => h z.1 z.2 (extraction hz)

theorem pickLe {x : List α} {f g : α → List α → ℝ}
    (h : ∀ a y, (a::y).Perm x → f a y ≤ g a y) : pick x f ≤ pick x g := by
  induction x generalizing f g with
  | nil => exact le_rfl
  | cons a x ih =>
    rw [pickCons,pickCons a x g]
    exact add_le_add (h a x (.refl _)) (ih fun b y hy =>
      h b (a::y) ((List.Perm.swap _ _ _).trans (hy.cons a)))

theorem pickAdd (x : List α) (f g : α → List α → ℝ) :
    pick x (fun a y => f a y + g a y) = pick x f + pick x g := by
  induction x generalizing f g with
  | nil => simp only [pickNil,add_zero]
  | cons a x ih =>
    rw [pickCons,pickCons a x f,pickCons a x g,
      ih (fun b y => f b (a::y)) (fun b y => g b (a::y))]
    ring

theorem pickMul (x : List α) (c : ℝ) (f : α → List α → ℝ) :
    pick x (fun a y => c * f a y) = c * pick x f := by
  induction x generalizing f with
  | nil => simp only [pickNil,mul_zero]
  | cons a x ih =>
    rw [pickCons,pickCons a x f,ih (fun b y => f b (a::y)),mul_add]

theorem pickPairs (x : List α) (f : α → α → List α → ℝ) :
    pick x (fun a y => pick y (fun b z => f a b z)) =
    pick x (fun b y => pick y (fun a z => f a b z)) := by
  induction x generalizing f with
  | nil => rfl
  | cons c x ih =>
    simp only [pickCons]
    rw [pickAdd x (fun a z => f a c z) (fun a y => pick y (fun b z => f a b (c::z))),
      pickAdd x (fun b z => f c b z) (fun b y => pick y (fun a z => f a b (c::z))),
      ih (fun a b z => f a b (c::z))]
    ring

theorem pickSwap (x : List α) (u : List β) (f : α → List α → β → List β → ℝ) :
    pick x (fun a y => pick u (fun b v => f a y b v)) =
    pick u (fun b v => pick x (fun a y => f a y b v)) := by
  induction x generalizing f with
  | nil =>
    simp only [pickNil]
    simp [pick]
  | cons a x ih =>
    simp only [pickCons]
    rw [pickAdd u (fun b v => f a x b v)
        (fun b v => pick x (fun c y => f c (a::y) b v)),
      ih (fun c y => f c (a::y))]

theorem pickRepeat (r : ℕ) (a : α) (x : List α) (f : α → List α → ℝ) :
    pick (List.replicate r a ++ x) f =
    r * f a (List.replicate (r-1) a ++ x) +
      pick x (fun b y => f b (List.replicate r a ++ y)) := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,pickCons,ih (fun b y => f b (a::y))]
    cases r with
    | zero => simp
    | succ r =>
      simp only [Nat.add_sub_cancel,List.replicate_succ,List.cons_append,Nat.cast_succ]
      ring

#print axioms extraction
#print axioms extractionSize
#print axioms pickNil
#print axioms pickCons
#print axioms pickEq
#print axioms pickLe
#print axioms pickAdd
#print axioms pickMul
#print axioms pickPairs
#print axioms pickSwap
#print axioms pickRepeat
end Gap287.G41.Reverse
