import G41Greedy
import G41Prefix

/-! Reversed correction at the paid level .56986, with no floating point
or subdivision. Use the last slot that failed the greedy shared test. -/
namespace Gap287.G41.Cells
set_option maxHeartbeats 4000000

/-- A single d for both the actual shared length and the top of the shift window. -/
def Selected (l : List ℝ) (s r v : ℝ) : Prop :=
  ∃ d, Totals l s r d ∧ 2*unit9 ≤ d ∧ d ≤ 4*unit9 ∧ 2*(r+v)-d ≤ 15*unit9

private lemma fourth {a b c p s r v : ℝ}
    (hc : Cubic true [a,b,c,p] 0.56986) (hp : unit9 < p)
    (g : Greedy v [c,b,a] s r) (hv : v ≤ 4*unit9)
    (level : r+p+v < a+b+c+2*p) : Selected [a,b,c,p] s (r+p) v := by
  have z : 9*unit9 = 0.56986 := by norm_num [unit9]
  have pos : 0 < unit9 := by norm_num [unit9]
  obtain ⟨_,ha,h1,_,hb,_,_,ht,h3,_⟩ := hc
  have ab := ha b (by simp)
  have bc := hb c (by simp)
  have cp := ht p (by simp)
  have one := h1 rfl
  have three := h3 rfl
  rcases secondChoice g (by linarith) with choice | h
  · refine ⟨b+p,?_,by linarith,by linarith,by linarith⟩
    simpa using concatenate choice (Totals.once p .nil)
  · refine ⟨2*p,?_,by linarith,by linarith,?_⟩
    · simpa using concatenate (greedyZero g) (Totals.twice p .nil)
    · rcases h with h|⟨h,k⟩
      · linarith
      · rcases le_or_gt (3*unit9) (2*c) with w|w <;> linarith

private lemma sixth {a b c d e p s r v : ℝ}
    (hc : Cubic true [a,b,c,d,e,p] 0.56986) (hp : unit9 < p)
    (g : Greedy v [e,d,c,b,a] s r) (hv : s ≤ 4*unit9)
    (level : r+p+v ≤ 9*unit9) : Selected [a,b,c,d,e,p] s (r+p) v := by
  have z : 9*unit9 = 0.56986 := by norm_num [unit9]
  have pos : 0 < unit9 := by norm_num [unit9]
  obtain ⟨hna,ha,_,_,hb,_,_,hc',_,_,hd,_,_,he,h5,_⟩ := hc
  have ab := ha b (by simp)
  have bc := hb c (by simp)
  have cd := hc' d (by simp)
  have de := hd e (by simp)
  have ep := he p (by simp)
  have five := h5 rfl
  rcases chooseOne (l := [e,d,c,b]) g hna with all|⟨q,hq,choice⟩
  · simp only [List.sum_cons,List.sum_nil] at all
    linarith
  · have bounds : unit9 < q ∧ q ≤ b := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl <;> constructor <;> linarith
    obtain ⟨lo,hi⟩ := bounds
    refine ⟨q+2*p,?_,by linarith,by linarith,by linarith⟩
    simpa using concatenate choice (Totals.twice p .nil)

/-- The chosen slots are the greedy failures. Choose their inside copies now. -/
theorem chooseCopies {pre : List ℝ} {p s r v : ℝ}
    (hc : Cubic true (pre.reverse ++ [p]) 0.56986)
    (hl : ∀ q ∈ pre.reverse ++ [p], unit9 < q)
    (g : Greedy v pre s r) (fail : v < s+p) (lo : 0 ≤ v) (hi : v ≤ 4*unit9) :
    r+p+v ≤ 9*unit9 ∧ Selected (pre.reverse ++ [p]) s (r+p) v := by
  have z : 9*unit9 = 0.56986 := by norm_num [unit9]
  have a := greedyZero g
  have e := totalSum a
  have hp := hl p (by simp)
  have hp' := firstBound hc (p := p) (by simp)
  have hd := doubledAfter (l := pre.reverse) (t := [p]) (doubled hc (by simp))
  have h₂ : 2*p ≤ 0.56986-pre.reverse.sum := hd.2.1
  have hsum : r+p+v < pre.reverse.sum+2*p := by linarith
  have room : r+p+v ≤ 9*unit9 := by linarith
  refine ⟨room,?_⟩
  by_cases easy : 2*(pre.reverse.sum+2*p)-p ≤ 15*unit9
  · rcases le_or_gt (2*unit9) p with h|h
    · refine ⟨p,?_,h,by linarith,by linarith⟩
      simpa using concatenate a (Totals.once p .nil)
    · refine ⟨2*p,?_,by linarith,by linarith,by linarith⟩
      simpa using concatenate a (Totals.twice p .nil)
  · rcases exceptionalPositions hc hl (lt_of_not_ge easy) with
      ⟨a,b,c,rfl⟩|⟨a,b,c,d,e,rfl⟩
    · apply fourth hc hp g hi
      simp at hsum
      linarith
    · exact sixth hc hp g ((greedyCap g lo).trans hi) room

private lemma withShift {l : List ℝ} {s r d w : ℝ}
    (h : Totals l s r d) (hs : s ≤ w+0.02499)
    (hr : r+max s w ≤ 0.56986) (hd : 3*d ≤ 1.8998-2*0.56986)
    (hf : 2*r-d+2*max s w ≤ 0.8998) : Prefix l w 0.56986 := by
  have lo : w ≤ max s w := le_max_right _ _
  have hi : max s w ≤ w+0.02499 := max_le hs (by linarith)
  refine ⟨max s w-w,by linarith,by linarith,?_⟩
  rw [show w+(max s w-w) = max s w by ring, ← List.append_nil l]
  apply prepend h
  change 0 ≤ _ ∧ 0 ≤ _ ∧ 0 ≤ _ ∧ 0 ≤ _
  exact ⟨sub_nonneg.mpr (le_max_left _ _),by linarith,by linarith,by linarith⟩

theorem reversePrefix {l : List ℝ} {w : ℝ}
    (hc : Cubic true l 0.56986) (hl : ∀ p ∈ l, unit9 < p)
    (lo : 0.033 ≤ w) (hi : w ≤ 0.225020) : Prefix l w 0.56986 := by
  let v := w+0.02499
  have vl : 0 ≤ v := by unfold v; linarith
  have vh : v ≤ 4*unit9 := by unfold v unit9; linarith
  obtain ⟨s,r,g⟩ := greedyExists l.reverse v
  have hs : s ≤ w+0.02499 := greedyCap g vl
  have ts := greedyZero g
  rw [List.reverse_reverse] at ts
  have z := sumRoom (doubled hc (by simp)) (by norm_num [unit9]) hl
  have total := totalSum ts
  rcases greedyLast g with er|⟨pre,p,t,s₀,r₀,e,h,fail,es,er⟩
  · have hi' : max s w ≤ w+0.02499 := max_le hs (by linarith)
    exact withShift ts hs (by linarith) (by norm_num) (by linarith)
  · rw [List.reverse_reverse] at e
    have lead : Cubic true (pre.reverse ++ [p]) 0.56986 :=
      cubicInitial (t := t) (by rwa [← e])
    have large : ∀ q ∈ pre.reverse ++ [p], unit9 < q := by
      intro q hq
      apply hl
      rw [e]
      exact List.mem_append_left _ hq
    obtain ⟨hr,d,a,dl,dh,db⟩ := chooseCopies lead large h fail vl vh
    have all : Totals l s r d := by
      rw [e,es,er]
      simpa using concatenate a (allShared t)
    apply withShift all hs
    · unfold v unit9 at hr
      unfold unit9 at z
      rcases le_total s w with sw|ws
      · rw [max_eq_right sw]; linarith
      · rw [max_eq_left ws]; linarith
    · unfold unit9 at dh
      linarith
    · unfold v unit9 at db
      unfold unit9 at dl z
      rcases le_total s w with sw|ws
      · rw [max_eq_right sw]; linarith
      · rw [max_eq_left ws]; linarith

/-- A universal packing of the complete upper list, including forgotten slots. -/
theorem reverseCoverage {l : List ℝ} {w : ℝ} (hc : Cubic true l 0.56986)
    (lo : 0.033 ≤ w) (hi : w ≤ 0.225020) : ∃ ρ s r d, Fits l w 0.56986 ρ s r d := by
  obtain ⟨a,t,rfl,ha,ht⟩ := isolate hc
  apply completePrefix (reversePrefix (cubicInitial hc) ha lo hi)
    (doubledAfter (doubled hc (by simp))) (by norm_num)
  intro p hp
  exact (ht p hp).trans (by norm_num [unit9])

theorem reversedPrime {l : List ℝ} {ν : ℝ} (hc : Cubic true l 0.56986)
    (lo : 0.0588 ≤ ν) (hi : ν ≤ 0.221) :
    ∃ ρ s r d, Fits l (ν-0.025-0.000002) 0.56986 ρ s r d :=
  reverseCoverage hc (by linarith) (by linarith)

#print axioms chooseCopies
#print axioms reversePrefix
#print axioms reverseCoverage
#print axioms reversedPrime
end Gap287.G41.Cells
