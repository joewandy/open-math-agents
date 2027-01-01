import G41HBBlendPool

/-! The direct positive row uses one adaptive request. The negative
row uses the three original requests with signs minus, plus, minus.
The reversed kernel uses one request with the empty mark list. -/
noncomputable section
namespace Gap287.G41.HB.Blend
open Finset Rosser
open scoped Classical
set_option maxHeartbeats 2500000

variable {a : Main.Data} {v i j : ℕ} {F : Finset Roots.Assignment}
    {c : Roots.Assignment → ℝ} {x : ℝ} {row : Cells.Row} {y : List ℕ}

abbrev directBranch (a : Main.Data) (v i j : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (row : Cells.Row) (y : List ℕ) (x : ℝ) (early u : Bool) :=
  branch a v i j F c (LogSwap.lists a.v y) x (Cells.tick (Price.actual row y)) directEnd
    early u (Price.plus row) (!Price.plus row)

theorem direct_plus (p : Price.plus row = true) (n : ℕ) :
    (Center.directKernel a v i j F c row y x n:ℂ) =
      directBranch a v i j F c row y x true true n := by
  rw [directBranch,branch_sum,Center.directKernel,Short.collect,Complex.ofReal_sum]
  refine sum_congr rfl fun t _ => ?_
  simp [Term.mix,p,Term.up,DirectTerms.level,branchRequest,Slot.top]

theorem direct_minus (p : Price.plus row = false) (n : ℕ) :
    (Center.directKernel a v i j F c row y x n:ℂ) =
      -directBranch a v i j F c row y x true false n +
      (directBranch a v i j F c row y x true true n +
        -directBranch a v i j F c row y x false true n) := by
  simp only [directBranch,branch_sum,Center.directKernel,Short.collect,Complex.ofReal_sum,
    ← sum_neg_distrib,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : 2*directEnd ≤ Cells.tick (Price.actual row y) - (Draws.logs a.v t).sum
  · simp [Term.mix,p,Term.up,DirectTerms.level,branchRequest,Slot.top,h]
    ring
  simp [Term.mix,p,DirectTerms.level,h]

theorem reverse_eq (n : ℕ) :
    (Center.listKernel a v i j F c x n:ℂ) =
    branch a v i j F c {[]} x reverseLevel reverseEnd true true false false n := by
  rw [branch_sum,sum_filter,sum_singleton]
  simp [branchRequest,Slot.top,Draws.logs,Center.listKernel,Term.switched,Term.up]

namespace Span
universe u
variable {P : Type u} {good : P → Prop} {f : P → ℕ → ℕ → ℂ}
    {matchOn : ℕ → ℕ → Prop} {K : ℕ → ℂ} {C : ℝ}

theorem negate (s : Span good f matchOn K C) : Span good f matchOn (fun n => -K n) C := by
  simpa using s.scale (-1)

theorem direct (h : ∀ early u : Bool, (early = true ∨ u = true) →
    (Price.plus row = true → early = true ∧ u = true) →
    Span good f matchOn (directBranch a v i j F c row y x early u) C) :
    Span good f matchOn (fun n => (Center.directKernel a v i j F c row y x n:ℂ)) (3*C) := by
  have middle := h true true (Or.inl rfl) (fun _ => ⟨rfl,rfl⟩)
  cases p : Price.plus row with
  | true =>
    exact (middle.congr (fun m n _ => direct_plus p (m*n))).mono
      (by linarith only [middle.nonneg])
  | false =>
    have x₀ := h true false (Or.inl rfl) (by simp [p])
    have y₀ := h false true (Or.inr rfl) (by simp [p])
    have all := x₀.negate.add (middle.add y₀.negate)
    exact (all.congr (fun m n _ => direct_minus p (m*n))).mono (by linarith)

theorem reverse (s : Span good f matchOn
    (branch a v i j F c {[]} x reverseLevel reverseEnd true true false false) C) :
    Span good f matchOn (fun n => (Center.listKernel a v i j F c x n:ℂ)) C :=
  s.congr fun m n _ => reverse_eq (m*n)

#print axioms negate
#print axioms direct
#print axioms reverse
end Span
#print axioms direct_plus
#print axioms direct_minus
#print axioms reverse_eq
end Gap287.G41.HB.Blend
end
