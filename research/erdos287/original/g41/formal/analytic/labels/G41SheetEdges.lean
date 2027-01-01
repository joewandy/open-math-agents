import G41SheetFamily

noncomputable section G41DetectEdges

/-! Both kinds of complementary labels have original occurrences.
Use those occurrences to recover the lower bounds on the extra
auxiliary modulus needed at the smooth edges. -/
namespace Gap287.G41.Roster.Data
open Finset Double Real HB HB.Dilated Detector Detector.Chart Detector.Sheet
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {U V W L H : Type} {z : Data U V W L H} {F k : ℕ}
    {x Q S R : ℝ} {o : Bars (log x)} (s : z.Sound) (t : Intervals z o Q S R)
    (w : z.Fees) (h : Marked.Height k (log x))
    (n : z.Counts (LabelCount.m (log x)))

include t in
theorem ends : Ends o (z.plans s) := by
  constructor
  · intro i _ u hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    exact ⟨(t.d _ (slots hy).2.2.2).1,y,hy,rfl⟩
  intro i _ u hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  exact ⟨(t.d _ (slots hy).2.2.2).1,y,hy,rfl⟩

include t w h n in
theorem ranges (unit : ∀ r ∈ z.outside, ∀ y ∈ z.inside r,
      ((z.family s).atom r y).q.Coprime F) :
    Ranges (z.plans s) F S R (log x) (LabelCount.m (log x)) := by
  refine ⟨t.s,?_,unit,fun _ _ _ hy => (fees w hy).2.2,n.out,?_,LabelCount.allowance h⟩
  · intro r hr y hy
    rw [(parts s hr hy).2.1]
    exact t.r r hr y hy
  intro r hr a
  apply le_trans _ (n.inn r hr a)
  apply card_le_card
  intro y hy
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨h₁,((parts s hr h₁).2.1).symm.trans h₂⟩

include t w h n in
theorem bill (rp : 0 < R) :
    Binding.Inventory o R (z.plans s) (LabelCount.m (log x)) (LabelCount.m (log x)) :=
  inventory s t w n rp (LabelCount.m_pos h)
    ((LabelCount.m_le _).trans (exp_le_exp.mpr
      (rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.032:ℝ) ≤ 0.038))))

end Gap287.G41.Roster.Data
end G41DetectEdges
