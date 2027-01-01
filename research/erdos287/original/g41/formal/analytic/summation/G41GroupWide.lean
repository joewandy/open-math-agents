import G41GroupWords

noncomputable section G41DetectWide

/-! Use the original cell certificate at the shifted short exponent.
The raw signed window includes the two narrow end strips omitted by
the convenient cubic wrapper. Both lie in the certified interval. -/
namespace Gap287.G41.Slot.Grouping
open Finset Real Rosser HB Deal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

variable {m l i v : ℕ} {a : Main.Data} {x ν : ℝ} {early u adapt neg : Bool}
    {s y : List ℕ} {p : Coord m l} {E : Roots.Assignment} {row : Cells.Row}

theorem fit_direct (vp : 0 < a.v) (hr : row ∈ Cells.signedRows)
    (hy : y ∈ Price.pieces row.bins) (ht : primes p ∈ LogSwap.lists a.v y)
    (off : u = false → neg = true)
    (h : accepted a v i E s x (Cells.tick (Price.actual row y)) directEnd early u adapt neg p)
    (nu : ν ∈ Set.Icc (0.06499:ℝ) 0.33334) :
    Fits a.v (Cells.tick (Price.actual row y)) ν p := by
  let B := Cells.tick (Price.actual row y)
  have ready := (DirectTerms.certified vp hr hy ht).1
  have hl : late p ∈ rules (Partner.L a v (top directEnd (level a.v B p) adapt)) u
      (level a.v B p*a.v) := (mem_product.mp h.2.2.1).2
  have sub := large_end vp hl
  obtain ⟨_,ord,leg⟩ := ruleSpec.mp hl
  have lim := (terminal vp sub).2
  have c := normalized vp (fun q hq => (blockSpec.mp (sub q hq)).1) ord leg
  have g : u = false → 2*directEnd ≤ level a.v B p := fun he => h.2.1 (off he)
  have eq : level a.v B p = B-(Draws.logs a.v (primes p)).sum := by rw [logs_sum];rfl
  rw [eq] at g c
  have h₂ := Cells.doubled c (by
    intro no q hq
    have b₀ := g no
    exact (mul_le_mul_of_nonneg_left (lim q hq) (by norm_num : (0:ℝ) ≤ 2)).trans b₀)
  have e : 0.03998 ≤ ν-0.025-0.000002 := by linarith only [nu.1]
  have f : ν-0.025-0.000002 ≤ 0.30834 := by linarith only [nu.2]
  rw [Fits,costs_eq]
  exact (Cells.direct ready e f h₂ lim).2

end Gap287.G41.Slot.Grouping
end G41DetectWide
