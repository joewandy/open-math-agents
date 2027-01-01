import G41Selection
import Mathlib.Tactic.Positivity

/-! Multiply bin weights and sum over all labelled assignments.
Removing a slot may be done on either side of the assignment. -/
namespace Gap287.G41.Reverse
set_option maxHeartbeats 4000000

noncomputable def weight (q : ℕ) (s : ℝ) : ℝ := 1 / (q+s)
noncomputable def assign : List ℕ → List ℝ → ℝ
  | _, [] => 1
  | x, s::u => pick x fun a y => weight a s * assign y u

def good (x : List ℕ) : Prop := ∀ q ∈ x, 4 ≤ q
def cube (u : List ℝ) : Prop := ∀ s ∈ u, 0 ≤ s ∧ s ≤ 1

theorem pickGood {x y : List ℕ} {a : ℕ} (g : good x) (h : (a::y).Perm x) :
    4 ≤ a ∧ good y :=
  ⟨g _ (h.mem_iff.mp (.head _)),fun q m => g q (h.mem_iff.mp (.tail _ m))⟩

theorem cubePerm {u v : List ℝ} (h : u.Perm v) (c : cube u) : cube v :=
  fun s hs => c s (h.mem_iff.mpr hs)

theorem cubeCons {u : List ℝ} {s : ℝ} : cube (s::u) ↔ (0 ≤ s ∧ s ≤ 1) ∧ cube u := by
  simp only [cube,List.forall_mem_cons]

theorem weightNonnegative (q : ℕ) {s : ℝ} (h : 0 ≤ s) : 0 ≤ weight q s := by
  unfold weight
  positivity

theorem assignNonnegative (x : List ℕ) {u : List ℝ} (h : cube u) : 0 ≤ assign x u := by
  induction u generalizing x with
  | nil => simp [assign]
  | cons s u ih =>
    obtain ⟨a,b⟩ := cubeCons.mp h
    have z : pick x (fun _ _ => 0) = 0 := by simp [pick]
    rw [assign,← z]
    exact pickLe fun q y _ => mul_nonneg (weightNonnegative q a.1) (ih y b)

theorem twoSlots (x : List ℕ) (s t : ℝ) (u : List ℝ) :
    assign x (s::t::u) = pick x (fun a y =>
      pick y (fun b z => weight a s * weight b t * assign z u)) := by
  rw [assign]
  apply pickEq
  intro a y h
  rw [assign,← pickMul]
  exact pickEq (fun b z _ => (mul_assoc _ _ _).symm)

theorem assignPerm {u v : List ℝ} (p : u.Perm v) (x : List ℕ) :
    assign x u = assign x v := by
  induction p generalizing x with
  | nil => rfl
  | cons s h ih =>
    rw [assign,assign]
    apply pickEq
    intro a y _
    rw [ih]
  | swap s t u =>
    rw [twoSlots,twoSlots,pickPairs x (fun a b z => weight a t * weight b s * assign z u)]
    apply pickEq
    intro a y _
    apply pickEq
    intro b z _
    rw [mul_comm (weight b t)]
  | trans _ _ ih jh => exact (ih _).trans (jh _)

/-- Select the coordinate carrying a fixed first label. -/
theorem assignLabel (a : ℕ) (x : List ℕ) (u : List ℝ) (n : u.length = x.length+1) :
    assign (a::x) u = pick u (fun s v => weight a s * assign x v) := by
  induction u generalizing x with
  | nil => simp at n
  | cons s u ih =>
    rw [assign,pickCons,pickCons]
    apply congrArg (weight a s * assign x u + ·)
    calc
      _ = pick x (fun b y =>
        pick u (fun t v => weight b s * (weight a t * assign y v))) := by
          apply pickEq
          intro b y p
          have h := p.length_eq
          simp only [List.length_cons] at n h
          rw [ih y (by omega),pickMul]
      _ = _ := by
          rw [pickSwap x u (fun b y t v => weight b s * (weight a t * assign y v))]
          apply pickEq
          intro t v _
          rw [assign,← pickMul]
          exact pickEq fun b y _ => mul_left_comm _ _ _

#print axioms pickGood
#print axioms cubePerm
#print axioms cubeCons
#print axioms weightNonnegative
#print axioms assignNonnegative
#print axioms twoSlots
#print axioms assignPerm
#print axioms assignLabel
end Gap287.G41.Reverse
