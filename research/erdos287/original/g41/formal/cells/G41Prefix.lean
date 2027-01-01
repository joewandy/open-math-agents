import G41Cells

/-! The relevant upper Rosser prefix has at most six entries.
Only positions four and six can require an earlier inside copy. -/
namespace Gap287.G41.Cells
set_option maxHeartbeats 3000000

noncomputable def unit9 : ℝ := 0.56986/9

theorem cubicInitial {l t : List ℝ} {flag : Bool} {b : ℝ} (h : Cubic flag (l ++ t) b) :
    Cubic flag l b := by
  induction l generalizing flag b with
  | nil => trivial
  | cons p l ih =>
    obtain ⟨hn,ho,hf,ht⟩ := h
    exact ⟨hn,fun q hq => ho q (List.mem_append_left _ hq),hf,ih ht⟩

theorem doubledAfter {l t : List ℝ} {b : ℝ} (h : Double (l ++ t) b) :
    Double t (b-l.sum) := by
  induction l generalizing b with
  | nil => simpa using h
  | cons p l ih =>
    rw [List.sum_cons, ← sub_sub]
    exact ih h.2.2

theorem isolate {l : List ℝ} {flag : Bool} {b : ℝ} (h : Cubic flag l b) :
    ∃ a t : List ℝ, l = a ++ t ∧ (∀ p ∈ a, unit9 < p) ∧ ∀ p ∈ t, p ≤ unit9 := by
  induction l generalizing flag b with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons p l ih =>
    obtain ⟨_,ho,_,ht⟩ := h
    by_cases hp : unit9 < p
    · obtain ⟨a,t,e,ha,hs⟩ := ih ht
      refine ⟨p::a,t,by simp [e],?_,hs⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hm
      · exact hp
      · exact ha x hm
    · refine ⟨[],p::l,rfl,by simp,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hm
      · exact le_of_not_gt hp
      · exact (ho x hm).trans (le_of_not_gt hp)

theorem sumRoom {l : List ℝ} {b : ℝ} (h : Double l b)
    (hb : unit9 ≤ b) (hl : ∀ p ∈ l, unit9 < p) : l.sum + unit9 ≤ b := by
  induction l generalizing b with
  | nil => simpa
  | cons p t ih =>
    obtain ⟨_,hp,ht⟩ := h
    have z := hl p (.head _)
    have k := ih ht (by linarith) (fun q hq => hl q (.tail _ hq))
    rw [List.sum_cons]
    linarith

theorem sixSlots {l : List ℝ} (h : Cubic true l 0.56986)
    (hl : ∀ p ∈ l, unit9 < p) : l.length ≤ 6 := by
  rcases l with _|⟨a,l⟩
  · norm_num
  rcases l with _|⟨b,l⟩
  · norm_num
  rcases l with _|⟨c,l⟩
  · norm_num
  rcases l with _|⟨d,l⟩
  · norm_num
  rcases l with _|⟨e,l⟩
  · norm_num
  rcases l with _|⟨f,l⟩
  · norm_num
  rcases l with _|⟨g,l⟩
  · norm_num
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hg,_⟩ := h
  have z : 9*unit9 = 0.56986 := by norm_num [unit9]
  linarith [hg rfl,hl a (by simp),hl b (by simp),hl c (by simp),hl d (by simp),
    hl e (by simp),hl f (by simp),hl g (by simp)]

theorem firstBound {l : List ℝ} {p : ℝ} (hc : Cubic true l 0.56986) (hp : p ∈ l) :
    p ≤ 3*unit9 := by
  cases l with
  | nil => simp at hp
  | cons x l =>
    obtain ⟨_,ho,hx,_⟩ := hc
    have h : p ≤ x := by
      rcases List.mem_cons.mp hp with rfl|hm
      · exact le_rfl
      · exact ho p hm
    unfold unit9
    linarith [hx rfl]

/-- The single last slot pays the needed lower bound on d except
possibly at positions four and six. Lists are in reverse order here. -/
theorem exceptionalPositions {pre : List ℝ} {p : ℝ}
    (hc : Cubic true (pre.reverse ++ [p]) 0.56986)
    (hl : ∀ q ∈ pre.reverse ++ [p], unit9 < q)
    (bad : 15*unit9 < 2*(pre.reverse.sum + 2*p) - p) :
    (∃ a b c : ℝ, pre = [c,b,a]) ∨
    (∃ a b c d e : ℝ, pre = [e,d,c,b,a]) := by
  have z : 9*unit9 = 0.56986 := by norm_num [unit9]
  have k := sixSlots hc hl
  simp only [List.length_append,List.length_reverse,List.length_cons,List.length_nil] at k
  have hp := hl p (by simp)
  have j := firstBound hc (p := p) (by simp)
  rcases pre with _|⟨a,pre⟩
  · simp at bad
    linarith
  rcases pre with _|⟨b,pre⟩
  · have ha := firstBound hc (p := a) (by simp)
    simp at bad
    linarith
  rcases pre with _|⟨c,pre⟩
  · change Cubic true [b,a,p] 0.56986 at hc
    obtain ⟨_,_,_,_,_,_,_,_,hp₃,_⟩ := hc
    simp at bad
    linarith [hp₃ rfl]
  rcases pre with _|⟨d,pre⟩
  · exact .inl ⟨c,b,a,rfl⟩
  rcases pre with _|⟨e,pre⟩
  · change Cubic true [d,c,b,a,p] 0.56986 at hc
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp₅,_⟩ := hc
    simp at bad
    linarith [hp₅ rfl]
  rcases pre with _|⟨f,pre⟩
  · exact .inr ⟨e,d,c,b,a,rfl⟩
  · simp at k

#print axioms cubicInitial
#print axioms doubledAfter
#print axioms isolate
#print axioms sumRoom
#print axioms sixSlots
#print axioms firstBound
#print axioms exceptionalPositions
end Gap287.G41.Cells
