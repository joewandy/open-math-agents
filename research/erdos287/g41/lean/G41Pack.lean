import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Completion of the reversed packing after an arbitrary feasible prefix.
Each slot is either shared or copied twice. All choices use one final shift. -/
namespace Gap287.G41
set_option maxHeartbeats 2500000

/-- Four choices in order: shared, DD, DF, FF. The copy order is immaterial. -/
def Pack : List ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  | [], X, Y, Z, G => 0 ≤ X ∧ 0 ≤ Y ∧ 0 ≤ Z ∧ 0 ≤ G
  | p :: l, X, Y, Z, G =>
      Pack l (X-p) Y Z G ∨ Pack l X (Y-2*p) Z (G-p) ∨
      Pack l X (Y-p) (Z-p) (G-p) ∨ Pack l X Y (Z-2*p) (G-p)

/-- Earlier slots plus twice the next slot never exceed the initial budget. -/
def Double : List ℝ → ℝ → Prop
  | [], _ => True
  | p :: l, b => 0 ≤ p ∧ 2*p ≤ b ∧ Double l (b-p)

/-- Residual capacities at shift x from the lower endpoint. -/
def Room (X Y Z G η x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ η ∧ 0 ≤ X+x ∧ 0 ≤ Y ∧ 0 ≤ Z-2*x ∧ 0 ≤ G-x

private lemma copies (p Y Z : ℝ) (h : 3*p ≤ Y+Z) :
    2*p ≤ Y ∨ p ≤ Y ∧ p ≤ Z ∨ 2*p ≤ Z := by
  by_cases hy : 2*p ≤ Y
  · exact .inl hy
  by_cases hz : 2*p ≤ Z
  · exact .inr (.inr hz)
  exact .inr (.inl ⟨by linarith, by linarith⟩)

private lemma shrink {X Y Z τ : ℝ} (tiny : X ≤ τ ∨ Y ≤ τ ∨ Z ≤ τ)
    {x y z : ℝ} (hx : x ≤ X) (hy : y ≤ Y) (hz : z ≤ Z) :
    x ≤ τ ∨ y ≤ τ ∨ z ≤ τ := by
  rcases tiny with h|h|h
  · exact .inl (hx.trans h)
  · exact .inr (.inl (hy.trans h))
  · exact .inr (.inr (hz.trans h))

/-- Once one of the three capacities is small, lock the shift.
No upper bound on the slots beyond the doubled tests is needed. -/
theorem fixed (l : List ℝ) (X Y Z G τ : ℝ)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hg : 0 ≤ G)
    (sum : Y+Z = 2*G+τ) (hd : Double l (X+G))
    (tiny : X ≤ τ ∨ Y ≤ τ ∨ Z ≤ τ) : Pack l X Y Z G := by
  induction l generalizing X Y Z G with
  | nil => exact ⟨hx,hy,hz,hg⟩
  | cons p l ih =>
    obtain ⟨hn,hp,hl⟩ := hd
    by_cases h : p ≤ X
    · left
      refine ih _ _ _ _ (by linarith) hy hz hg sum ?_ (shrink tiny (by linarith) le_rfl le_rfl)
      rwa [show X-p+G = X+G-p by ring]
    have drop : Double l (X+(G-p)) := by rwa [← add_sub_assoc]
    have room : 2*p ≤ Y ∨ p ≤ Y ∧ p ≤ Z ∨ 2*p ≤ Z := by
      rcases tiny with e|e|e
      · exact copies p Y Z (by linarith)
      · exact .inr (.inr (by linarith))
      · exact .inl (by linarith)
    right
    rcases room with e|⟨a,b⟩|e
    · exact .inl (ih _ _ _ _ hx (by linarith) hz (by linarith) (by linarith) drop
        (shrink tiny le_rfl (by linarith) le_rfl))
    · exact .inr (.inl (ih _ _ _ _ hx (by linarith) (by linarith) (by linarith)
        (by linarith) drop (shrink tiny le_rfl (by linarith) (by linarith))))
    · exact .inr (.inr (ih _ _ _ _ hx hy (by linarith) (by linarith) (by linarith) drop
        (shrink tiny le_rfl le_rfl (by linarith))))

/-- In the absence of a lock, both ends of the full interval are feasible.
A left truncation binds X. A right truncation binds Z or G. -/
private lemma ends {X Y Z G η τ : ℝ} (ht : 0 ≤ τ) (sum : Y+Z = 2*G+τ)
    (hr : ∃ x, Room X Y Z G η x)
    (free : ¬ ∃ x, Room X Y Z G η x ∧ (X+x ≤ τ ∨ Y ≤ τ ∨ Z-2*x ≤ τ)) :
    0 ≤ X ∧ η ≤ G ∧ 2*η ≤ Z := by
  obtain ⟨x,h0,hη,hx,hy,hz,hg⟩ := hr
  have left : 0 ≤ X := by
    by_contra h
    apply free
    exact ⟨-X, ⟨by linarith, by linarith, by linarith, hy, by linarith, by linarith⟩,
      .inl (by linarith)⟩
  refine ⟨left, ?_⟩
  by_cases h : 2*G ≤ Z
  · have hG : η ≤ G := by
      by_contra e
      apply free
      exact ⟨G, ⟨by linarith, by linarith, by linarith, hy, by linarith, by linarith⟩,
        .inr (.inl (by linarith))⟩
    exact ⟨hG, by linarith⟩
  · have hZ : 2*η ≤ Z := by
      by_contra e
      apply free
      exact ⟨Z/2, ⟨by linarith, by linarith, by linarith, hy, by linarith, by linarith⟩,
        .inr (.inr (by linarith))⟩
    exact ⟨by linarith, hZ⟩

/-- Starting with one feasible prefix, pack every remaining slot at ONE
shift in the original interval. Each step retains all shifts consistent
with its choice, so the final witness can depend on the entire list. -/
theorem completion (l : List ℝ) (X Y Z G η τ : ℝ)
    (ht : 0 ≤ τ) (sum : Y+Z = 2*G+τ) (hr : ∃ x, Room X Y Z G η x)
    (hd : Double l (X+G)) (small : ∀ p ∈ l, p ≤ 2*η+τ) :
    ∃ x, Room X Y Z G η x ∧ Pack l (X+x) Y (Z-2*x) (G-x) := by
  induction l generalizing X Y Z G with
  | nil =>
    obtain ⟨x,h⟩ := hr
    exact ⟨x,h,h.2.2⟩
  | cons p l ih =>
    by_cases lock : ∃ x, Room X Y Z G η x ∧ (X+x ≤ τ ∨ Y ≤ τ ∨ Z-2*x ≤ τ)
    · obtain ⟨x,r,tiny⟩ := lock
      obtain ⟨hx,hy,hz,hg⟩ := r.2.2
      refine ⟨x,r,fixed _ _ _ _ _ τ hx hy hz hg (by linarith) ?_ tiny⟩
      rwa [show X+x+(G-x) = X+G by ring]
    obtain ⟨left,hi,top⟩ := ends ht sum hr lock
    obtain ⟨_,h0,hη,_,hy,_,_⟩ := hr
    have hnη : 0 ≤ η := h0.trans hη
    obtain ⟨hn,hp,hl⟩ := hd
    have sub : ∀ q ∈ l, q ≤ 2*η+τ := fun q h => small q (.tail _ h)
    by_cases fit : p ≤ X+η
    · have next : Room (X-p) Y Z G η η :=
        ⟨hnη,le_rfl,by linarith,hy,by linarith,by linarith⟩
      have drop : Double l (X-p+G) := by rwa [show X-p+G = X+G-p by ring]
      obtain ⟨x,⟨a,b,c,d,e,f⟩,pack⟩ := ih _ _ _ _ sum ⟨η,next⟩ drop sub
      rw [show X-p+x = X+x-p by ring] at pack
      exact ⟨x,⟨a,b,by linarith,d,e,f⟩,.inl pack⟩
    have low := small p (.head _)
    have drop : Double l (X+(G-p)) := by rwa [← add_sub_assoc]
    rcases copies p Y Z (by linarith) with h|⟨h,k⟩|h
    · have next : Room X (Y-2*p) Z (G-p) η 0 :=
        ⟨le_rfl,hnη,by linarith,by linarith,by linarith,by linarith⟩
      obtain ⟨x,⟨a,b,c,d,e,f⟩,pack⟩ := ih X (Y-2*p) Z (G-p) (by linarith) ⟨0,next⟩ drop sub
      rw [show G-p-x = G-x-p by ring] at pack
      exact ⟨x,⟨a,b,c,hy,e,by linarith⟩,.inr (.inl pack)⟩
    · have next : Room X (Y-p) (Z-p) (G-p) η 0 :=
        ⟨le_rfl,hnη,by linarith,by linarith,by linarith,by linarith⟩
      obtain ⟨x,⟨a,b,c,d,e,f⟩,pack⟩ := ih X (Y-p) (Z-p) (G-p) (by linarith) ⟨0,next⟩ drop sub
      rw [show G-p-x = G-x-p by ring, show Z-p-2*x = Z-2*x-p by ring] at pack
      exact ⟨x,⟨a,b,c,hy,by linarith,by linarith⟩,.inr (.inr (.inl pack))⟩
    · have next : Room X Y (Z-2*p) (G-p) η 0 :=
        ⟨le_rfl,hnη,by linarith,hy,by linarith,by linarith⟩
      obtain ⟨x,⟨a,b,c,d,e,f⟩,pack⟩ := ih X Y (Z-2*p) (G-p) (by linarith) ⟨0,next⟩ drop sub
      rw [show G-p-x = G-x-p by ring, show Z-2*p-2*x = Z-2*x-2*p by ring] at pack
      exact ⟨x,⟨a,b,c,hy,by linarith,by linarith⟩,.inr (.inr (.inr pack))⟩

#print axioms fixed
#print axioms completion
end Gap287.G41
