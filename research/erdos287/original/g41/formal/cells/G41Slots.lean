import G41Pack
import G41Trace

/-! Labelled prefix slots, their completion and the interface to the trace inequalities. -/
namespace Gap287.G41.Cells
set_option maxHeartbeats 3000000

/-- Totals s, r, d in the order of the slots. The outside sum is 2*r-d.
The single-inside case may use the first column. -/
inductive Totals : List ℝ → ℝ → ℝ → ℝ → Prop
  | nil : Totals [] 0 0 0
  | share {l : List ℝ} {s r d : ℝ} (p : ℝ) : Totals l s r d → Totals (p::l) (s+p) r d
  | twice {l : List ℝ} {s r d : ℝ} (p : ℝ) : Totals l s r d → Totals (p::l) s (r+p) (d+2*p)
  | once {l : List ℝ} {s r d : ℝ} (p : ℝ) : Totals l s r d → Totals (p::l) s (r+p) (d+p)
  | outside {l : List ℝ} {s r d : ℝ} (p : ℝ) : Totals l s r d → Totals (p::l) s (r+p) d

theorem totalSum {l : List ℝ} {s r d : ℝ} (h : Totals l s r d) : s+r = l.sum := by
  induction h with
  | nil => simp
  | _ => rw [List.sum_cons]; linarith

theorem prepend {l t : List ℝ} {s r d X Y Z G : ℝ} (h : Totals l s r d)
    (q : Pack t (X-s) (Y-d) (Z-(2*r-d)) (G-r)) : Pack (l ++ t) X Y Z G := by
  induction h generalizing X Y Z G with
  | nil => simpa using q
  | @share l s r d p _ ih =>
    left
    apply ih
    rw [show X-p-s = X-(s+p) by ring]
    exact q
  | @twice l s r d p _ ih =>
    right; left
    apply ih
    rw [show Y-2*p-d = Y-(d+2*p) by ring,
      show Z-(2*r-d) = Z-(2*(r+p)-(d+2*p)) by ring,
      show G-p-r = G-(r+p) by ring]
    exact q
  | @once l s r d p _ ih =>
    right; right; left
    apply ih
    rw [show Y-p-d = Y-(d+p) by ring,
      show Z-p-(2*r-d) = Z-(2*(r+p)-(d+p)) by ring,
      show G-p-r = G-(r+p) by ring]
    exact q
  | @outside l s r d p _ ih =>
    right; right; right
    apply ih
    rw [show Z-2*p-(2*r-d) = Z-(2*(r+p)-d) by ring,
      show G-p-r = G-(r+p) by ring]
    exact q

theorem packTotals {l : List ℝ} {X Y Z G : ℝ} (a : Pack l X Y Z G) :
    ∃ s r d, Totals l s r d ∧ s ≤ X ∧ r ≤ G ∧ d ≤ Y ∧ 2*r-d ≤ Z := by
  induction l generalizing X Y Z G with
  | nil =>
    obtain ⟨hx,hy,hz,hg⟩ := a
    exact ⟨0,0,0,.nil,hx,hg,hy,by linarith⟩
  | cons p l ih =>
    rcases a with a|a|a|a
    · obtain ⟨s,r,d,h,x,g,y,z⟩ := ih a
      exact ⟨_,_,_,.share p h,by linarith,g,y,z⟩
    · obtain ⟨s,r,d,h,x,g,y,z⟩ := ih a
      exact ⟨_,_,_,.twice p h,x,by linarith,by linarith,by linarith⟩
    · obtain ⟨s,r,d,h,x,g,y,z⟩ := ih a
      exact ⟨_,_,_,.once p h,x,by linarith,by linarith,by linarith⟩
    · obtain ⟨s,r,d,h,x,g,y,z⟩ := ih a
      exact ⟨_,_,_,.outside p h,x,by linarith,y,by linarith⟩

/-- A single shift and a placement of the marked prefix. -/
def Prefix (l : List ℝ) (w b : ℝ) : Prop :=
  ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 0.02499 ∧
    Pack l (w+ρ) ((1.8998-2*b)/3) (0.8998-2*(w+ρ)) (b-(w+ρ))

/-- The marked prefix and the unmarked tail use one common shift. -/
structure Fits (l : List ℝ) (w b ρ s r d : ℝ) : Prop where
  lower : 0 ≤ ρ
  upper : ρ ≤ 0.02499
  assignment : Totals l s r d
  shared : s ≤ w+ρ
  rest : r ≤ b-(w+ρ)
  inside : 3*d ≤ 1.8998-2*b
  outside : 2*r-d ≤ 0.8998-2*(w+ρ)
  packed : Pack l (w+ρ) ((1.8998-2*b)/3) (0.8998-2*(w+ρ)) (b-(w+ρ))

/-- Apply the existing completion theorem at the actual residual level. -/
theorem completePrefix {l t : List ℝ} {w b : ℝ} (h : Prefix l w b)
    (hd : Double t (b-l.sum))
    (ht : 0 ≤ (1.8998-2*b)/3+0.8998-2*b)
    (hc : ∀ p ∈ t, p ≤ 2*0.02499+((1.8998-2*b)/3+0.8998-2*b)) :
    ∃ ρ s r d, Fits (l ++ t) w b ρ s r d := by
  obtain ⟨x,hx,hy,pk⟩ := h
  obtain ⟨s,r,d,h,hs,hr,hi,ho⟩ := packTotals pk
  have eq := totalSum h
  obtain ⟨ρ,⟨hρ,hρ',_⟩,u⟩ := completion t (w-s) ((1.8998-2*b)/3-d)
    (0.8998-2*w-(2*r-d)) (b-w-r) 0.02499 _ ht (by linarith)
    ⟨x,hx,hy,by linarith,by linarith,by linarith,by linarith⟩
    (by rwa [show w-s+(b-w-r) = b-l.sum by linarith]) hc
  have v : Pack (l ++ t) (w+ρ) ((1.8998-2*b)/3) (0.8998-2*(w+ρ)) (b-(w+ρ)) := by
    apply prepend h
    rw [show w+ρ-s = w-s+ρ by ring,
      show 0.8998-2*(w+ρ)-(2*r-d) = 0.8998-2*w-(2*r-d)-2*ρ by ring,
      show b-(w+ρ)-r = b-w-r-ρ by ring]
    exact u
  obtain ⟨s',r',d',a,c,e,f,g⟩ := packTotals v
  exact ⟨ρ,s',r',d',hρ,hρ',a,c,e,by linarith,g,v⟩

/-- Ordinary two-bin placement for the smooth-factor alternative. -/
def Split : List ℝ → ℝ → ℝ → Prop
  | [], X, G => 0 ≤ X ∧ 0 ≤ G
  | p::l, X, G => Split l (X-p) G ∨ Split l X (G-p)

theorem splitOfPack {l : List ℝ} {X Y Z G : ℝ} (h : Pack l X Y Z G) : Split l X G := by
  induction l generalizing X Y Z G with
  | nil => exact ⟨h.1,h.2.2.2⟩
  | cons p l ih =>
    rcases h with h|h|h|h
    · exact .inl (ih h)
    · exact .inr (ih h)
    · exact .inr (ih h)
    · exact .inr (ih h)

private lemma splitTail {l : List ℝ} {X G b : ℝ} (h : Double l b)
    (hx : 0 ≤ X) (hg : 0 ≤ G) (hb : b ≤ X+G) : Split l X G := by
  induction l generalizing X G b with
  | nil => exact ⟨hx,hg⟩
  | cons p l ih =>
    obtain ⟨_,hp,hl⟩ := h
    by_cases hs : p ≤ X
    · exact .inl (ih hl (by linarith) hg (by linarith))
    · exact .inr (ih hl hx (by linarith) (by linarith))

theorem completeSplit {l t : List ℝ} {X G b : ℝ} (h : Split l X G)
    (hd : Double t (b-l.sum)) (hb : b ≤ X+G) : Split (l ++ t) X G := by
  induction l generalizing X G b with
  | nil => exact splitTail hd h.1 h.2 (by simpa using hb)
  | cons p l ih =>
    rw [List.sum_cons, ← sub_sub] at hd
    rcases h with h|h
    · exact .inl (ih h hd (by linarith))
    · exact .inr (ih h hd (by linarith))

/-- All four bounds on the *same* aggregate totals go into the trace.
The rounding, short divisor and auxiliary choices are still explicit inputs. -/
theorem traceFromFit {l : List ℝ} {ν b ρ s₀ r₀ d₀ : ℝ}
    (a : Fits l (ν-0.025-0.000002) b ρ s₀ r₀ d₀)
    (hb : 0.45 ≤ b ∧ b ≤ 0.57158) (s r σ ε d : ℝ)
    (hq : σ ≤ 0.025-ρ) (he : ε ≤ ρ+0.000000002)
    (hs : s ≤ s₀+0.0000001) (hr : r ≤ r₀+0.0000041)
    (hd : d ≤ d₀+0.0000001) (hf : 2*r-d ≤ 2*r₀-d₀+0.0000081)
    (hl : s+r+σ+ε ≥ 0.49999999995) :
    let B := ν+r+ε-0.025
    let X := s+r+σ+ε-0.025
    X ≥ 0.47499999995 ∧ B-X ≥ 0.000001 ∧
    B ≤ 0.57452 ∧ d ≤ 0.342 ∧
    2*B-d ≤ 0.89982 ∧ 2*B+3*d ≤ 1.89982 :=
  fromSlots ν b ρ _ s r σ ε d s₀ r₀ d₀ _ rfl hb a.shared a.rest a.inside a.outside
    hq he hs hr hd hf hl

#print axioms totalSum
#print axioms prepend
#print axioms packTotals
#print axioms completePrefix
#print axioms splitOfPack
#print axioms completeSplit
#print axioms traceFromFit
end Gap287.G41.Cells
