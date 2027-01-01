import G41GroupCost

noncomputable section G41DetectRegroup

/-! Charge the two finite partitions uniformly. The second may use
any split depending on the first group. An empty group contributes
the empty combination. -/
namespace Gap287.G41.Slot.Grouping
open Finset Real Rosser HB Deal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

universe u
variable {m l n h : ℕ} {f : Input m} {w : Raw} {T : Finset Raw}
    {q d : PartSize} {c : Roots.Assignment → ℝ}
    {P : Type u} {good : P → Prop} {φ : P → ℕ → ℕ → ℂ} {on : ℕ → ℕ → Prop}
    (a : Legal f) (r : Group f n h l T) (s₀ : Split f q d)

def base (p : Coord m l) : Coord m l := fun i => Slot.base (p i)

theorem equal_code {p : Coord m l} (hw : w ∈ pieceAt T q d p) :
    nominal (coord m l q d w) = base p := by
  funext i
  exact congrArg Slot.base (congrFun (mem_filter.mp hw).2 i)

include a r s₀ in
theorem within (p : Coord m l) :
    ∀ t ∈ labels m l (pieceAt T q d p) q d, Within (base p) t.2 := by
  intro t ht
  obtain ⟨w,hw,rfl⟩ := mem_labels.mp ht
  have b := (original a s₀ (r.sub (mem_filter.mp hw).1)).1
  rw [← equal_code hw]
  exact nominal_ok (fun i => (b i).1)

include a r in
theorem lift (q d : PartSize) (hl : l ≤ 10^12)
    (e : Blend.Span good φ on (feeTotal f c h l T q d)
      ((50*log (Blend.bound (log f.x)))^(f.tests l).length)) :
    Blend.Span good φ on (sum f c T) (Blend.box (log f.x)) := by
  have h := a.scale.last
  have b := Blend.gateCharge h (norm_eq f).le (Blend.gateLength h (bounds a hl).1)
  exact ((e.scale (norm f:ℂ)).mono b).congr fun _ _ _ => amount a r q d c _

include a r s₀ in
theorem regroup (c : Roots.Assignment → ℝ) (z : ℕ) :
    sum f c T z = ∑ p ∈ codes m l f.x, sum f c (pieceAt T q d p) z := by
  have e : ∀ w ∈ T, code m l q d w ∈ codes m l f.x :=
    fun _ hw => codes_mem (original a s₀ (r.sub hw)).1
  rw [sum,← sum_fiberwise_of_maps_to e]
  rfl

theorem empty (s : T = ∅) {u : ℝ} (up : 0 ≤ u) :
    Blend.Span good φ on (sum f c T) u := by
  subst T
  exact (Blend.Span.zero.mono up).congr (fun _ _ _ => by simp [sum])

include a r s₀ in
theorem inner (hl : l ≤ 10^12) (e : ∀ p : Coord m l, (pieceAt T q d p).Nonempty →
      Blend.Span good φ on (sum f c (pieceAt T q d p)) (Blend.box (log f.x))) :
    Blend.Span good φ on (sum f c T) (Blend.codeCost (log f.x)) := by
  have b := a.scale.last
  refine (Blend.Span.codes (G:=fun p => sum f c (pieceAt T q d p))
    b a.marked hl a.scale.pos ((le_add_of_nonneg_right zero_le_one).trans
      (Blend.bound_endpoint b a.scale.pos)) ?_).congr (fun _ _ _ => regroup a r s₀ c _)
  intro p _
  by_cases z : (pieceAt T q d p).Nonempty
  · exact e p z
  exact empty (not_nonempty_iff_eq_empty.mp z) (Blend.box_pos b).le

include a r s₀ in
theorem outer (hl : l ≤ 10^12) (e : ∀ p : Coord m l, (pieceAt T q d p).Nonempty →
      Blend.Span good φ on (sum f c (pieceAt T q d p)) (Blend.codeCost (log f.x))) :
    Blend.Span good φ on (sum f c T) (Blend.batchCost (log f.x)) := by
  have b := a.scale.last
  refine (Blend.Span.batchCodes (G:=fun p => sum f c (pieceAt T q d p))
    b a.marked hl a.scale.pos ((le_add_of_nonneg_right zero_le_one).trans
      (Blend.bound_endpoint b a.scale.pos)) ?_).congr (fun _ _ _ => regroup a r s₀ c _)
  intro p _
  by_cases z : (pieceAt T q d p).Nonempty
  · exact e p z
  exact empty (not_nonempty_iff_eq_empty.mp z) (Blend.cost_pos b).le

end Gap287.G41.Slot.Grouping
end G41DetectRegroup
