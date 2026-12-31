import WindowSteps

namespace Gap287.Windows
open Gap287.G35
set_option maxHeartbeats 4200000

/-- Decreasing nonnegative lengths bounded by u, with the odd cubic test
expressed in log lengths and t the remaining capacity. Equality is allowed. -/
def Cubic : List ℝ → ℝ → ℝ → Prop
  | [], _, _ => True
  | [a], u, t => 0 ≤ a ∧ a ≤ u ∧ 3*a ≤ t
  | a::b::l, u, t => 0 ≤ b ∧ b ≤ a ∧ a ≤ u ∧ 3*a ≤ t ∧ Cubic l b (t-a-b)

theorem doubled : ∀ (l : List ℝ) (u t : ℝ), Cubic l u t → Double l t
  | [], _, _, _ => trivial
  | [_], _, _, h => by
    obtain ⟨hn, _, ht⟩ := h
    exact ⟨hn, by linarith, trivial⟩
  | a::b::l, _, t, h => by
    obtain ⟨hn, ho, _, ht, hl⟩ := h
    exact ⟨by linarith, by linarith, hn, by linarith, doubled l b (t-a-b) hl⟩

theorem small : ∀ (l : List ℝ) (u t : ℝ), Cubic l u t →
    u ≤ 0.059268 → ∀ p ∈ l, p ≤ 0.059268
  | [], _, _, _, _ => by simp
  | [_], _, _, h, hu => by
    obtain ⟨_, a, _⟩ := h
    simpa using le_trans a hu
  | a::b::l, _, t, h, hu => by
    obtain ⟨_, ho, ha, _, hl⟩ := h
    have hb := ho.trans (ha.trans hu)
    intro p hp
    rw [List.mem_cons, List.mem_cons] at hp
    rcases hp with rfl|rfl|hp
    · exact ha.trans hu
    · exact hb
    · exact small l b (t-a-b) hl hb p hp

theorem firstSmall {a u t : ℝ} {l : List ℝ} (h : Cubic (a::l) u t)
    (ha : a ≤ 0.059268) : ∀ p ∈ a::l, p ≤ 0.059268 := by
  apply small _ a t _ ha
  cases l with
  | nil => exact ⟨h.1, le_rfl, h.2.2⟩
  | cons b l => exact ⟨h.1, h.2.1, le_rfl, h.2.2.2⟩

theorem shortResidual {u t : ℝ} {l : List ℝ} (h : Cubic l u t)
    (ht : t ≤ 3*0.059268) : ∀ p ∈ l, p ≤ 0.059268 := by
  rcases l with _|⟨a,l⟩
  · simp
  have h3 : 3*a ≤ t := by
    cases l with
    | nil => exact h.2.2
    | cons b l => exact h.2.2.2.1
  exact firstSmall h (by linarith)

theorem trim (l : List ℝ) (w : ℝ) (h : Front w (l++[0])) : Front w l := by
  have aux (s d f g : ℝ) : Pack (l++[0]) s d f g → Pack l s d f g := by
    clear h
    induction l generalizing s d f g with
    | nil => simp [Pack]
    | cons a l ih =>
      intro p
      rcases p with h|h|h
      · exact Or.inl (ih _ _ _ _ h)
      · exact Or.inr (Or.inl (ih _ _ _ _ h))
      · exact Or.inr (Or.inr (ih _ _ _ _ h))
  exact aux _ _ _ _ h

theorem finish {w : ℝ} (hw : Window w) (x y : List ℝ)
    (hb : Double (x++y) 0.560) (hp : Front w x)
    (hu : ∀ p ∈ y, p ≤ 0.059268) :
    Pack (x++y) w 0.255668 (0.3636-w) (0.560-w) := by
  apply guide x y _ _ _ _ 0.059268 _ _ _ hu hp
  · rcases hw with h|h|h <;> linarith
  · linarith
  · rwa [show w+(0.560-w) = 0.560 by ring]

/-- All three marked windows and every finite unmarked Rosser prefix. -/
theorem windows {w : ℝ} (hw : Window w) (l : List ℝ) (hl : Cubic l 0.560 0.560) :
    Pack l w 0.255668 (0.3636-w) (0.560-w) := by
  have hx := doubled _ _ _ hl
  rcases l with _|⟨a,l⟩
  · rcases hw with h|h|h <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rcases l with _|⟨b,l⟩
  · obtain ⟨hn, _, ha⟩ := hl
    apply finish hw [a] [] hx _ (by simp)
    apply trim [a] w
    apply trim [a,0] w
    apply trim [a,0,0] w
    exact four hw ha (by linarith) hn le_rfl le_rfl le_rfl
  obtain ⟨hb, hab, _, ha, hl⟩ := hl
  rcases l with _|⟨c,l⟩
  · apply finish hw [a,b] [] hx _ (by simp)
    apply trim [a,b] w
    apply trim [a,b,0] w
    exact four hw ha (by linarith) hab hb le_rfl le_rfl
  rcases l with _|⟨d,l⟩
  · obtain ⟨hn, hbc, hc⟩ := hl
    apply finish hw [a,b,c] [] hx _ (by simp)
    apply trim [a,b,c] w
    exact four hw ha (by linarith) hab hbc hn le_rfl
  obtain ⟨hd, hcd, hbc, hc, hl⟩ := hl
  have fr4 : Front w [a,b,c,d] := four hw ha (by linarith) hab hbc hcd hd
  rcases l with _|⟨e,l⟩
  · exact finish hw [a,b,c,d] [] hx fr4 (by simp)
  by_cases he : e ≤ 0.059268
  · exact finish hw [a,b,c,d] (e::l) hx fr4 (firstSmall hl he)
  rcases l with _|⟨f,l⟩
  · obtain ⟨hn, hde, ht⟩ := hl
    apply finish hw [a,b,c,d,e] [] hx _ (by simp)
    apply trim [a,b,c,d,e] w
    exact six hw ha (by linarith) (by linarith) hab hbc hcd hde hn (lt_of_not_ge he) le_rfl
  obtain ⟨hf, hef, hde, ht, hl⟩ := hl
  have fr6 : Front w [a,b,c,d,e,f] :=
    six hw ha (by linarith) (by linarith) hab hbc hcd hde hef (lt_of_not_ge he) hf
  rcases l with _|⟨g,l⟩
  · exact finish hw [a,b,c,d,e,f] [] hx fr6 (by simp)
  by_cases hg : g ≤ 0.059268
  · exact finish hw [a,b,c,d,e,f] (g::l) hx fr6 (firstSmall hl hg)
  rcases l with _|⟨h,l⟩
  · obtain ⟨hn, hfg, hg3⟩ := hl
    apply finish hw [a,b,c,d,e,f,g] [] hx _ (by simp)
    apply trim [a,b,c,d,e,f,g] w
    exact eight hw (by linarith) hab hbc hcd hde hef hfg hn (lt_of_not_ge hg)
  obtain ⟨hh, hgh, hfg, hg3, hl⟩ := hl
  apply finish hw [a,b,c,d,e,f,g,h] l hx
  · exact eight hw (by linarith) hab hbc hcd hde hef hfg hgh (lt_of_not_ge hg)
  · exact shortResidual hl (by linarith)

#print axioms doubled
#print axioms small
#print axioms firstSmall
#print axioms shortResidual
#print axioms trim
#print axioms finish
#print axioms windows
end Gap287.Windows
