import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two-bin and prefix proof adapts G22 Packing. Here the excess
capacity varies and a marked tail can be certified in four ways. -/
namespace Gap287.G35

/-- Residual capacities s, d, f and one additional budget shared by the last two bins. -/
def Pack : List ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  | [], s, d, f, g => 0 ≤ s ∧ 0 ≤ d ∧ 0 ≤ f ∧ 0 ≤ g
  | p :: l, s, d, f, g =>
      Pack l (s-p) d f g ∨ Pack l s (d-p) f (g-p) ∨ Pack l s d (f-p) (g-p)

/-- The two-slot inequality applies at every step of the ordered list. -/
def Double : List ℝ → ℝ → Prop
  | [], _ => True
  | p :: l, b => 0 ≤ p ∧ 2*p ≤ b ∧ Double l (b-p)

private lemma two (x : List ℝ) (s d f g : ℝ)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (room : g ≤ d ∨ g ≤ f) (hx : Double x (s+g)) : Pack x s d f g := by
  induction x generalizing s d f g with
  | nil => exact ⟨hs, hd, hf, hg⟩
  | cons p l ih =>
    obtain ⟨hn, hp, h⟩ := hx
    by_cases he : p ≤ s
    · left
      apply ih _ _ _ _ (by linarith) hd hf hg room
      rwa [show s-p+g = s+g-p by ring]
    have hl : Double l (s+(g-p)) := by rwa [← add_sub_assoc]
    rcases room with r|r
    · exact Or.inr (Or.inl (ih _ _ _ _ hs (by linarith) hf (by linarith)
        (.inl (by linarith)) hl))
    · exact Or.inr (Or.inr (ih _ _ _ _ hs hd (by linarith) (by linarith)
        (.inr (by linarith)) hl))

private lemma nonneg {x : List ℝ} {s d f g b : ℝ}
    (hx : Double x b) (hp : Pack x s d f g) : 0 ≤ s ∧ 0 ≤ d ∧ 0 ≤ f := by
  induction x generalizing b s d f g with
  | nil => exact ⟨hp.1,hp.2.1,hp.2.2.1⟩
  | cons p l ih =>
    obtain ⟨hn, _, h⟩ := hx
    rcases hp with e|e|e <;> obtain ⟨_,_,_⟩ := ih h e <;> constructor
    all_goals try constructor
    all_goals linarith

theorem late (x : List ℝ) (s d f g τ : ℝ)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (ht : d+f = g+τ) (hx : Double x (s+g))
    (hu : ∀ p ∈ x, p ≤ τ) : Pack x s d f g := by
  induction x generalizing s d f g with
  | nil => exact ⟨hs, hd, hf, hg⟩
  | cons p l ih =>
    by_cases h : g ≤ d ∨ g ≤ f
    · exact two _ _ _ _ _ hs hd hf hg h hx
    push Not at h
    have h₀ := hu p (.head _)
    obtain ⟨_, _, hl⟩ := hx
    have hn : Double l (s+(g-p)) := by rwa [← add_sub_assoc]
    exact Or.inr (Or.inl (ih _ _ _ _ hs (by linarith) hf (by linarith)
      (by linarith) hn (fun t ht' => hu t (.tail _ ht'))))

theorem guide (x y : List ℝ) (s d f g τ : ℝ)
    (hg : 0 ≤ g) (ht : d+f = g+τ)
    (hx : Double (x ++ y) (s+g)) (hu : ∀ p ∈ y, p ≤ τ)
    (hp : Pack x s d f (d+f)) : Pack (x ++ y) s d f g := by
  have front : ∀ (l : List ℝ) (b : ℝ), Double (l ++ y) b → Double l b := by
    intro l
    induction l with
    | nil => exact fun _ _ => trivial
    | cons p l ih => exact fun b h => ⟨h.1,h.2.1,ih _ h.2.2⟩
  induction x generalizing s d f g with
  | nil => exact late _ _ _ _ _ _ hp.1 hp.2.1 hp.2.2.1 hg ht hx hu
  | cons p l ih =>
    have ⟨hs,hd,hf⟩ := nonneg (front _ _ hx) hp
    by_cases h : g ≤ d ∨ g ≤ f
    · exact two _ _ _ _ _ hs hd hf hg h hx
    push Not at h
    obtain ⟨_, _, hl⟩ := hx
    rcases hp with e|e|e
    · left
      refine ih _ _ _ _ hg ht ?_ e
      rwa [show s-p+g = s+g-p by ring]
    · have hh := (nonneg (front _ _ hl) e).2.1
      right; left
      refine ih _ _ _ _ (by linarith) (by linarith) ?_ ?_
      · rwa [← add_sub_assoc]
      · rwa [show d-p+f = d+f-p by ring]
    · have hh := (nonneg (front _ _ hl) e).2.2
      right; right
      refine ih _ _ _ _ (by linarith) (by linarith) ?_ ?_
      · rwa [← add_sub_assoc]
      · rwa [← add_sub_assoc]


/-- An alternative for a tail with no bound by the excess. If the first
capacity does not exceed the excess, the other two sum to at least s+g.
When g becomes binding we fall back to the earlier two-bin proof. -/
theorem tinyFirst (x : List ℝ) (s d f g τ : ℝ)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (ht : d+f = g+τ) (hx : Double x (s+g))
    (hu : s ≤ τ) : Pack x s d f g := by
  induction x generalizing d f g with
  | nil => exact ⟨hs, hd, hf, hg⟩
  | cons p l ih =>
    by_cases h : g ≤ d ∨ g ≤ f
    · exact two _ _ _ _ _ hs hd hf hg h hx
    push Not at h
    obtain ⟨_, hp, hl⟩ := hx
    have hn : Double l (s+(g-p)) := by rwa [← add_sub_assoc]
    by_cases fit : p ≤ d
    · exact Or.inr (Or.inl (ih _ _ _ (by linarith) hf (by linarith) (by linarith) hn))
    · exact Or.inr (Or.inr (ih _ _ _ hd (by linarith) (by linarith) (by linarith) hn))

theorem completion (x : List ℝ) (s d f g τ : ℝ)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (ht : d+f = g+τ) (hx : Double x (s+g))
    (rule : (∀ p ∈ x, p ≤ τ) ∨ s ≤ τ ∨ d ≤ τ ∨ f ≤ τ) : Pack x s d f g := by
  rcases rule with h|h|h|h
  · exact late _ _ _ _ _ _ hs hd hf hg ht hx h
  · exact tinyFirst _ _ _ _ _ _ hs hd hf hg ht hx h
  · exact two _ _ _ _ _ hs hd hf hg (.inr (by linarith)) hx
  · exact two _ _ _ _ _ hs hd hf hg (.inl (by linarith)) hx

#print axioms late
#print axioms guide
#print axioms tinyFirst
#print axioms completion
end Gap287.G35
