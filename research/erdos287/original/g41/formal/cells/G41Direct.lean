import G41Table

/-! Direct integration cells, with the exact paid level and no omissions. -/
namespace Gap287.G41.Cells
set_option maxHeartbeats 3000000

structure Cell where
  row : Row
  index : Fin row.count

def Cell.top (c : Cell) : List ℕ := c.row.top c.index

noncomputable def Cell.b (c : Cell) : ℝ := tick (c.row.level c.index)

def Cell.tape : List Cell :=
  signedRows.flatMap fun a => List.ofFn fun i : Fin a.count => Cell.mk a i

theorem tapeLength : Cell.tape.length = 3653461 := by
  rw [Cell.tape,List.length_flatMap]
  simp only [List.length_ofFn]
  exact dimensions.2

theorem rowReady {a : Row} (ha : a ∈ signedRows) {i : Fin a.count}
    {l : List ℝ} (h : Within l (a.top i)) : Ready l (tick (a.level i)) :=
  cellReady (List.all_eq_true.mp checkedRows _ ha) h

theorem tapeReady {c : Cell} (hc : c ∈ Cell.tape) {l : List ℝ} (h : Within l c.top) :
    Ready l c.b := by
  obtain ⟨a,ha,hi⟩ := List.mem_flatMap.mp hc
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hi
  exact rowReady ha h

/-- Both admissibility claims hold at the very price used by this cell.
Tails see the actual prefix, not an upper endpoint from the certificate. -/
theorem signedCoverage {c : Cell} (hc : c ∈ Cell.tape)
    {l t : List ℝ} (h : Within l c.top) {ν : ℝ}
    (lo : 0.065 ≤ ν) (hi : ν ≤ 1/3) {flag : Bool}
    (hd : Cubic flag t (c.b-l.sum))
    (hlo : flag = false → 2*(4/68) ≤ c.b-l.sum) (small : ∀ p ∈ t, p ≤ 4/68) :
    (0.45 ≤ c.b ∧ c.b ≤ 0.57158) ∧
    (1 ≤ 17*(c.b-l.sum) ∧ 17*(c.b-l.sum) ≤ 10) ∧
    Split (l ++ t) 0.185 0.405 ∧
    ∃ ρ s r d, Fits (l ++ t) (ν-0.025-0.000002) c.b ρ s r d := by
  have a := tapeReady hc h
  exact ⟨a.budget,a.range,directCubic a lo hi hd hlo small⟩

#print axioms tapeLength
#print axioms rowReady
#print axioms tapeReady
#print axioms signedCoverage
end Gap287.G41.Cells
