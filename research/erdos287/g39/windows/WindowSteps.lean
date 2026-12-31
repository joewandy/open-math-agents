import G35Pack

namespace Gap287.Windows
open Gap287.G35
set_option maxHeartbeats 2800000

def Window (w : ℝ) : Prop :=
  (0.036 ≤ w ∧ w ≤ 0.0835) ∨ (0.0985 ≤ w ∧ w ≤ 0.1765) ∨ (0.187 ≤ w ∧ w ≤ 0.241)

/-- Plan which terms go into the middle bin. Remaining terms stay in order. -/
inductive Middle : List ℝ → List ℝ → ℝ → Prop where
  | nil : Middle [] [] 0
  | here {x y t} (p : ℝ) : Middle x y t → Middle (p::x) y (p+t)
  | away {x y t} (p : ℝ) : Middle x y t → Middle (p::x) (p::y) t

theorem distribute {x y : List ℝ} {t : ℝ} (plan : Middle x y t)
    (s d f : ℝ) (hs : 0 ≤ s) (hd : t ≤ d) (hf : 0 ≤ f)
    (hy : Double y (s+f)) : Pack x s d f (d+f) := by
  induction plan generalizing s d f with
  | nil => exact ⟨hs,hd,hf,add_nonneg hd hf⟩
  | here p _ ih =>
    right
    left
    rw [show d+f-p = d-p+f by ring]
    exact ih s (d-p) f hs (by linarith) hf hy
  | away p _ ih =>
    obtain ⟨_, hu, hy⟩ := hy
    by_cases he : p ≤ s
    · left
      apply ih (s-p) d f (by linarith) hd hf
      rwa [show s-p+f = s+f-p by ring]
    · right
      right
      rw [show d+f-p = d+(f-p) by ring]
      apply ih s d (f-p) hs hd (by linarith)
      rwa [← add_sub_assoc]

def Front (w : ℝ) (l : List ℝ) : Prop :=
  Pack l w 0.255668 (0.3636-w) (0.255668+(0.3636-w))

theorem assign {x y : List ℝ} {t w : ℝ} (hw : Window w) (plan : Middle x y t)
    (hd : t ≤ 0.255668) (hy : Double y 0.3636) : Front w x := by
  apply distribute plan
  · rcases hw with h|h|h <;> linarith
  · exact hd
  · rcases hw with h|h|h <;> linarith
  · rwa [show w + (0.3636 - w) = 0.3636 by ring]

theorem four {w a b c d : ℝ} (hw : Window w) (ha : 3*a ≤ 0.560)
    (hc : a+b+3*c ≤ 0.560) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hd : 0 ≤ d) : Front w [a,b,c,d] := by
  have bc : b+c ≤ 0.255668 := by linarith
  have cd : c ≤ 0.112 := by linarith
  by_cases h : 0.0985 < d
  · have plan : Middle [a,b,c,d] [a,d] (b+(c+0)) :=
      .away a (.here b (.here c (.away d .nil)))
    apply assign hw plan (by linarith)
    exact ⟨by linarith, by linarith, hd, by linarith, trivial⟩
  rcases hw with hw|hw|hw
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr
      ⟨by linarith, by linarith, by linarith, by linarith⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl
      ⟨by linarith, by linarith, by linarith, by linarith⟩))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr
      ⟨by linarith, by linarith, by linarith, by linarith⟩))))))

theorem six {w a b c d e f : ℝ} (hw : Window w)
    (ha : 3*a ≤ 0.560) (hc : a+b+3*c ≤ 0.560) (he : a+b+c+d+3*e ≤ 0.560)
    (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c) (hde : e ≤ d) (hef : f ≤ e)
    (hs : 0.059268 < e) (hf : 0 ≤ f) : Front w [a,b,c,d,e,f] := by
  by_cases low : a ≤ 0.1672
  · by_cases small : a+d+e ≤ 0.255668
    · have plan : Middle [a,b,c,d,e,f] [b,c,f] (a+(d+(e+0))) :=
        .here a (.away b (.away c (.here d (.here e (.away f .nil)))))
      apply assign hw plan (by linarith)
      exact ⟨by linarith, by linarith, by linarith, by linarith, hf, by linarith, trivial⟩
    · have plan : Middle [a,b,c,d,e,f] [a,d,f] (b+(c+(e+0))) :=
        .away a (.here b (.here c (.away d (.here e (.away f .nil)))))
      apply assign hw plan (by linarith)
      exact ⟨by linarith, by linarith, by linarith, by linarith, hf, by linarith, trivial⟩
  · have plan : Middle [a,b,c,d,e,f] [b,c,d,e] (a+(f+0)) :=
      .here a (.away b (.away c (.away d (.away e (.here f .nil)))))
    apply assign hw plan (by linarith)
    exact ⟨by linarith, by linarith, by linarith, by linarith,
           by linarith, by linarith, by linarith, by linarith, trivial⟩

theorem eight {w a b c d e f g h : ℝ} (hw : Window w)
    (hg : a+b+c+d+e+f+3*g ≤ 0.560) (hab : b ≤ a) (hbc : c ≤ b)
    (hcd : d ≤ c) (hde : e ≤ d) (hef : f ≤ e) (hfg : g ≤ f) (hgh : h ≤ g)
    (hs : 0.059268 < g) : Front w [a,b,c,d,e,f,g,h] := by
  have plan : Middle [a,b,c,d,e,f,g,h] [a,b,c,d] (e+(f+(g+(h+0)))) :=
    .away a (.away b (.away c (.away d (.here e (.here f (.here g (.here h .nil)))))))
  apply assign hw plan (by linarith)
  exact ⟨by linarith, by linarith, by linarith, by linarith,
         by linarith, by linarith, by linarith, by linarith, trivial⟩

#print axioms distribute
#print axioms assign
#print axioms four
#print axioms six
#print axioms eight

end Gap287.Windows
