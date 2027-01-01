import G41GroupRequests

noncomputable section G41DetectBoth

/-! Both families of signed terms satisfy the original estimates, for
every ordered choice of distinct labels and both endpoint evaluations. -/
namespace Gap287.G41.Slot.Grouping
open Finset Real Rosser HB Deal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {a : Main.Data} {i j : ℕ} {row : Cells.Row} {y : List ℕ} {x : ℝ}
    (g : Setup.Genuine a.b 1) (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (ne : i ≠ j)
    (e : Roots.Expansion a 1 i j (Short.supportSet a i j) (Short.coefficient a i j))
    (z : Center.Context a i x) (sale : Invoice.Scale a.b.k x)

include g hi hj ne e z sale in
theorem directCase (big : Receipt.cut ≤ a.M)
    (hr : row ∈ Cells.signedRows) (hy : y ∈ Price.pieces row.bins) :
    Blend.directCase Roots.Assignment a i j row y x := by
  intro early u _ flags T n hn h _ l hl B full
  obtain ⟨w,hw⟩ := full
  have hw₀ : w ∈ (directInput a i j row y x early u).pool := (Blend.mem_batch.mp hw).1
  have ht : w.2.2.1 ∈ LogSwap.lists a.v y := (prior hw₀).2.1
  have d := legal_direct g hi hj ne e z hr hy flags big ht
  have vp := zero_lt_one.trans_le z.height.vp
  constructor
  · exact smooth d e hn hl h big (direct_split hr hy flags vp)
  intro M U N size nu r _
  exact signed d e hn hl h sale size (direct_fit hr hy flags vp nu) r

include g hi hj ne e z sale in
theorem reverseCase : Blend.reverseCase a i j x := by
  intro n hn h _ l hl B _ M U N size nu r _
  have d := legal_reverse g hi hj ne e z
  have vp := zero_lt_one.trans_le z.height.vp
  exact signed d e hn hl h sale size (reverse_fit vp nu) r

theorem both {M : ℕ} (big : Receipt.cut ≤ M) : Blend.required Roots.Assignment M := by
  let g := Setup.chosenSpec 1 (Or.inl rfl)
  let a := PairReturn.sample M
  intro i hi j hj _ ne
  have expn := Short.expansion g big hi hj ne
  constructor
  · intro row hr y hy t ht
    exact directCase g hi hj ne expn (Center.context (a:=a) g big hi ht)
      (Center.invoiceScale (a:=a) big hi ht) big hr hy
  intro t ht
  exact reverseCase g hi hj ne expn (Center.context (a:=a) g big hi ht)
    (Center.invoiceScale (a:=a) big hi ht)

end Gap287.G41.Slot.Grouping
end G41DetectBoth
