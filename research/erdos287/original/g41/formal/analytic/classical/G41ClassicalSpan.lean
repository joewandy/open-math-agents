import G41ClassicalConcrete
import G41ClassicalRanks
import G41HBBlendLink

/-! Type I at an accepted box, with the expansion cost measured only
by the number of fixed comparisons. The three fibre costs and all
rectangle dimensions have already been discharged. -/
noncomputable section
namespace Gap287.G41.Slot.Cut
open Finset Real Setup Large
open scoped Classical
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false

variable {m l i j v : ℕ} {a : Main.Data} {A : Box m l} {C : Cut m l} {x N : ℝ}
  {tests : List (Test (Pos m l))} {q : Pos m l → ℕ} {coeff : Roots.Assignment → ℂ}

theorem Replete.smoothSpan (r : C.Replete A tests N)
    (g : Genuine a.b v) (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (ne : i ≠ j)
    (height : Marked.Height a.b.k (log x)) (vw : a.v ≤ log x)
    (hm : m ≤ 5) (hl : l ≤ 10^12)
    (place : C.Placed (log x) q) (within : ∀ t ∈ A, Within q t.2)
    (s : Roots.Assignment × (Pos m l → ℕ) → List ℕ)
    (words : ∀ t ∈ A, Kept a v i j x t (s t))
    (hc : ∀ E ∈ A.image Prod.fst, ‖coeff E‖ ≤ 1) :
    HB.Blend.SmoothSpan Roots.Assignment x (256*Thin.Y x)
      (fun n => ∑ t ∈ A, coeff t.1 *
        (Center.test a i j t.1 (Term.primes (s t,late t.2) (primes t.2).toFinset) n : ℂ))
      ((50*log N)^tests.length) := by
  by_cases neA : A.Nonempty
  · obtain ⟨b,src⟩ := r.source g big hi hj ne height vw hm hl place within s words neA
    have rk := r.ranks (a:=a) (v:=v) (i:=i) (j:=j) (room_data height) height hm hl
      (fun t ht => (words t ht).1) (fun t ht => (words t ht).2.2.2.2)
    obtain ⟨J,T,z,P,cost,valid,eq⟩ := r.combination src rk hc
    refine ⟨J,T,z,fun k => (P k).block,cost,fun k hk => (valid k hk).block,?_⟩
    exact fun m n _ => by simpa only [Smooth.Rectangle.block_kernel] using eq (m*n)
  have n : 1 ≤ N := (by norm_num : (1:ℝ) ≤ 10^30).trans r.large
  have z : 0 ≤ (50*log N)^tests.length :=
    pow_nonneg (mul_nonneg (by norm_num) (log_nonneg n)) _
  rw [not_nonempty_iff_eq_empty.mp neA]
  simp only [sum_empty]
  exact HB.Blend.Span.zero.mono z

#print axioms Replete.smoothSpan
end Gap287.G41.Slot.Cut
end
