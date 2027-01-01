import G41Slots

/-! A verified checker for chains of closed intervals of w.
All integer quantities are in units of 1/136000000. -/
namespace Gap287.G41.Cells
set_option maxHeartbeats 3000000

noncomputable def tick (i : ℕ) : ℝ := (i : ℝ) / 136000000

theorem tickMono {i j : ℕ} (h : i ≤ j) : tick i ≤ tick j :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

private lemma tick_add (i j : ℕ) : tick (i+j) = tick i + tick j := by
  simp only [tick, Nat.cast_add, add_div]

private lemma tick_double (i : ℕ) : tick (2*i) = 2*tick i := by
  simp only [tick, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]

/-- No relabelling for tied bins. Every slot is bounded by its own cap. -/
def Within (l : List ℝ) (cap : List ℕ) : Prop :=
  List.Forall₂ (fun p x => 0 ≤ p ∧ p ≤ tick x) l cap

theorem withinSum {l : List ℝ} {cap : List ℕ} (h : Within l cap) :
    0 ≤ l.sum ∧ l.sum ≤ tick cap.sum := by
  induction h with
  | nil => simp [tick]
  | cons h _ ih =>
    rw [List.sum_cons,List.sum_cons,tick_add]
    exact ⟨add_nonneg h.1 ih.1,add_le_add h.2 ih.2⟩

structure Load where
  s : ℕ
  d : ℕ
  f : ℕ
  r : ℕ

/-- Base-four digits in slot order. 0 = shared, 1 = DD, 2 = DF, 3 = FF. -/
def load : List ℕ → ℕ → Load
  | [], _ => ⟨0,0,0,0⟩
  | x::xs, code =>
    let a := load xs (code/4)
    if code%4 = 0 then ⟨a.s+x,a.d,a.f,a.r⟩
    else if code%4 = 1 then ⟨a.s,a.d+2*x,a.f,a.r+x⟩
    else if code%4 = 2 then ⟨a.s,a.d+x,a.f+x,a.r+x⟩
    else ⟨a.s,a.d,a.f+2*x,a.r+x⟩

theorem loadSound {l : List ℝ} {cap : List ℕ} (h : Within l cap)
    {code : ℕ} {X Y Z G : ℝ}
    (s : tick (load cap code).s ≤ X)
    (d : tick (load cap code).d ≤ Y)
    (f : tick (load cap code).f ≤ Z)
    (r : tick (load cap code).r ≤ G) : Pack l X Y Z G := by
  induction h generalizing code X Y Z G with
  | nil =>
    simp only [load,tick,Nat.cast_zero,zero_div] at s d f r
    exact ⟨s,d,f,r⟩
  | @cons p x l cap hp _ ih =>
    have px := hp.2
    by_cases a : code%4 = 0
    · simp only [load,a,if_true,tick_add] at s d f r
      exact .inl (ih (code := code/4) (by linarith) d f r)
    by_cases b : code%4 = 1
    · simp [load,b,tick_add,tick_double] at s d f r
      exact .inr (.inl (ih (code := code/4) s (by linarith) f (by linarith)))
    by_cases c : code%4 = 2
    · simp [load,c,tick_add] at s d f r
      exact .inr (.inr (.inl (ih (code := code/4) s (by linarith) (by linarith) (by linarith))))
    · simp only [load,a,b,c,if_false,tick_add,tick_double] at s d f r
      exact .inr (.inr (.inr (ih (code := code/4) s d (by linarith) (by linarith))))

/-- A fixed assignment works for all w in [lo,hi]. Choose W = max(s,w).
Both s and hi are tested, even when lo is far below s. -/
def band (a : Load) (b lo hi : ℕ) : Bool :=
  decide (a.s ≤ lo+3398640 ∧
    3*a.d + 2*b ≤ 258372800 ∧
    a.s+a.r ≤ b ∧ hi+a.r ≤ b ∧
    a.f+2*a.s ≤ 122372800 ∧ a.f+2*hi ≤ 122372800)

private lemma bandSound {l : List ℝ} {cap : List ℕ} (h : Within l cap)
    {code b lo hi : ℕ} (ok : band (load cap code) b lo hi = true)
    {w : ℝ} (lft : tick lo ≤ w) (rgt : w ≤ tick hi) :
    Prefix l w (tick b) := by
  let a := load cap code
  change band a b lo hi = true at ok
  unfold band at ok
  obtain ⟨hs,hd,hg,hg',hf,hf'⟩ := of_decide_eq_true ok
  have hs₀ : tick a.s ≤ tick lo+0.02499 := by
    have g := tickMono hs
    rw [tick_add] at g
    norm_num [tick] at g ⊢
    linarith
  have hd₀ : tick a.d ≤ (1.8998-2*tick b)/3 := by
    have g := tickMono hd
    norm_num [tick] at g ⊢
    linarith
  have hg₀ : max (tick a.s) w ≤ tick b - tick a.r := by
    have g := tickMono hg
    have g' := tickMono hg'
    rw [tick_add] at g g'
    exact max_le (by linarith) (by linarith)
  have hf₀ : max (tick a.s) w ≤ (0.8998 - tick a.f)/2 := by
    have g := tickMono hf
    have g' := tickMono hf'
    rw [tick_add, tick_double] at g g'
    have e : tick 122372800 = 0.8998 := by norm_num [tick]
    exact max_le (by linarith) (by linarith)
  have lo₀ : w ≤ max (tick a.s) w := le_max_right _ _
  have hi₀ : max (tick a.s) w ≤ w+0.02499 := max_le (by linarith) (by linarith)
  refine ⟨max (tick a.s) w-w,by linarith,by linarith,?_⟩
  rw [show w+(max (tick a.s) w-w) = max (tick a.s) w by ring]
  apply loadSound h (code := code) (le_max_left _ _) hd₀
  · change tick a.f ≤ _
    linarith
  · change tick a.r ≤ _
    linarith

/-- A chain stores each code and the next threshold, not samples of w. -/
def chain (cap : List ℕ) (b stop : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | lo, [] => decide (stop ≤ lo)
  | lo, (code,hi)::cs => band (load cap code) b lo hi && chain cap b stop hi cs

/-- The last link must itself cover the endpoint. The empty chain
is harmless only for a strictly empty remaining interval. -/
def covers (cap : List ℕ) (b lo stop : ℕ) (cs : List (ℕ × ℕ)) : Bool :=
  match cs with
  | [] => false
  | (code,hi)::rest => band (load cap code) b lo hi && chain cap b stop hi rest

private lemma chainSound {l : List ℝ} {cap : List ℕ} (h : Within l cap)
    {b lo stop : ℕ} {cs : List (ℕ × ℕ)} (ok : chain cap b stop lo cs = true)
    {w : ℝ} (lft : tick lo < w) (rgt : w ≤ tick stop) : Prefix l w (tick b) := by
  induction cs generalizing lo with
  | nil =>
    simp only [chain,decide_eq_true_eq] at ok
    exact (not_lt.mpr (rgt.trans (tickMono ok)) lft).elim
  | cons link cs ih =>
    obtain ⟨code,hi⟩ := link
    simp only [chain,Bool.and_eq_true] at ok
    rcases le_or_gt w (tick hi) with hw|hw
    · exact bandSound h ok.1 lft.le hw
    · exact ih ok.2 hw

theorem coversSound {l : List ℝ} {cap : List ℕ} (h : Within l cap)
    {b lo stop : ℕ} {cs : List (ℕ × ℕ)} (ok : covers cap b lo stop cs = true)
    {w : ℝ} (lft : tick lo ≤ w) (rgt : w ≤ tick stop) : Prefix l w (tick b) := by
  cases cs with
  | nil => simp [covers] at ok
  | cons link cs =>
    obtain ⟨code,hi⟩ := link
    simp only [covers,Bool.and_eq_true] at ok
    rcases le_or_gt w (tick hi) with hw|hw
    · exact bandSound h ok.1 lft hw
    · exact chainSound h ok.2 hw rgt

#print axioms tickMono
#print axioms withinSum
#print axioms loadSound
#print axioms coversSound
end Gap287.G41.Cells
