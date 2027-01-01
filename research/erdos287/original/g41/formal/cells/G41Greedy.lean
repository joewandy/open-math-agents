import G41Slots

/-! A greedy shared subproduct and optional choices of the two copies.
The argument to Greedy is in reverse order, so its head was processed last. -/
namespace Gap287.G41.Cells
set_option maxHeartbeats 3000000

theorem concatenate {l t : List ℝ} {s r d x y z : ℝ}
    (a : Totals l s r d) (b : Totals t x y z) :
    Totals (l ++ t) (s+x) (r+y) (d+z) := by
  induction a with
  | nil => simpa using b
  | share p _ ih => simpa only [List.cons_append, add_right_comm _ p x] using Totals.share p ih
  | twice p _ ih =>
    simpa only [List.cons_append, add_right_comm _ p y, add_right_comm _ (2*p) z] using Totals.twice p ih
  | once p _ ih =>
    simpa only [List.cons_append, add_right_comm _ p y, add_right_comm _ p z] using Totals.once p ih
  | outside p _ ih => simpa only [List.cons_append, add_right_comm _ p y] using Totals.outside p ih

theorem allShared (l : List ℝ) : Totals l l.sum 0 0 := by
  induction l with
  | nil => exact .nil
  | cons p l ih =>
    rw [List.sum_cons,add_comm]
    exact .share p ih

inductive Greedy (v : ℝ) : List ℝ → ℝ → ℝ → Prop
  | start : Greedy v [] 0 0
  | keep {p s r : ℝ} {l : List ℝ} :
      Greedy v l s r → s+p ≤ v → Greedy v (p::l) (s+p) r
  | skip {p s r : ℝ} {l : List ℝ} :
      Greedy v l s r → v < s+p → Greedy v (p::l) s (r+p)

theorem greedyExists (l : List ℝ) (v : ℝ) : ∃ s r, Greedy v l s r := by
  induction l with
  | nil => exact ⟨0,0,.start⟩
  | cons p t ih =>
    obtain ⟨s,r,g⟩ := ih
    rcases le_or_gt (s+p) v with h|h
    · exact ⟨_,_,.keep g h⟩
    · exact ⟨_,_,.skip g h⟩

theorem greedyCap {l : List ℝ} {v s r : ℝ} (g : Greedy v l s r) (hv : 0 ≤ v) : s ≤ v := by
  induction g with
  | start => exact hv
  | keep _ h _ => exact h
  | skip _ _ ih => exact ih

theorem greedyZero {l : List ℝ} {v s r : ℝ} (g : Greedy v l s r) :
    Totals l.reverse s r 0 := by
  induction g with
  | start => exact .nil
  | @keep p _ _ _ _ _ ih =>
    simpa using concatenate ih (Totals.share p .nil)
  | @skip p _ _ _ _ _ ih =>
    simpa using concatenate ih (Totals.outside p .nil)

/-- After the last unshared slot, every slot contributes only to s. -/
theorem greedyLast {l : List ℝ} {v s r : ℝ} (g : Greedy v l s r) :
    r = 0 ∨ ∃ (pre : List ℝ) (p : ℝ) (t : List ℝ) (s₀ r₀ : ℝ),
      l.reverse = (pre.reverse ++ [p]) ++ t ∧
      Greedy v pre s₀ r₀ ∧ v < s₀+p ∧ s = s₀+t.sum ∧ r = r₀+p := by
  induction g with
  | start => exact .inl rfl
  | @skip p s r l h fail _ =>
    exact .inr ⟨l,p,[],s,r,by simp,h,fail,by simp,rfl⟩
  | @keep x _ _ _ _ _ ih =>
    rcases ih with h|⟨pre,p,t,s₀,r₀,e,a,b,c,d⟩
    · exact .inl h
    · exact .inr ⟨pre,p,t++[x],s₀,r₀,by rw [List.reverse_cons,e,List.append_assoc],
        a,b,by simp [c,add_assoc],d⟩

private lemma second {a b s r v : ℝ} (g : Greedy v [b,a] s r) :
    Totals [a,b] s r b ∨ r = 0 ∨ (r = a ∧ v < a) := by
  cases g with
  | keep h _ =>
    cases h with
    | keep h _ => cases h; exact .inr (.inl rfl)
    | skip h fail =>
      cases h
      exact .inr (.inr ⟨by simp,by simpa using fail⟩)
  | skip h _ =>
    exact .inl (by simpa using concatenate (greedyZero h) (Totals.once b .nil))

/-- With three earlier slots, either the second can contribute one copy,
or the first and third are the only possible unshared slots. -/
theorem secondChoice {a b c s r v : ℝ} (g : Greedy v [c,b,a] s r) (hc : 0 ≤ c) :
    Totals [a,b,c] s r b ∨ r ≤ c ∨ (r ≤ a+c ∧ v < a) := by
  cases g with
  | keep h _ =>
    rcases second h with z|z|⟨z,y⟩
    · exact .inl (by simpa using concatenate z (Totals.share c .nil))
    · exact .inr (.inl (by linarith))
    · exact .inr (.inr ⟨by linarith,y⟩)
  | skip h _ =>
    rcases second h with z|z|⟨z,y⟩
    · exact .inl (by simpa using concatenate z (Totals.outside c .nil))
    · exact .inr (.inl (by linarith))
    · exact .inr (.inr ⟨by linarith,y⟩)

/-- When a block after the first slot is not entirely shared, one
of its slots can contribute a single copy. -/
theorem chooseOne {l : List ℝ} {a s r v : ℝ} (g : Greedy v (l++[a]) s r) (ha : 0 ≤ a) :
    l.sum ≤ s ∨ ∃ p ∈ l, Totals (l++[a]).reverse s r p := by
  induction l generalizing s r with
  | nil =>
    change Greedy v [a] s r at g
    left
    cases g with
    | keep h _ => cases h; simpa
    | skip h _ => cases h; simp
  | cons x l ih =>
    change Greedy v (x::(l++[a])) s r at g
    cases g with
    | keep h _ =>
      rcases ih h with z|⟨p,hp,w⟩
      · left
        rw [List.sum_cons]
        linarith
      · exact .inr ⟨p,.tail _ hp,by simpa using concatenate w (Totals.share x .nil)⟩
    | skip h _ =>
      exact .inr ⟨x,.head _,by simpa using concatenate (greedyZero h) (Totals.once x .nil)⟩

#print axioms concatenate
#print axioms allShared
#print axioms greedyExists
#print axioms greedyCap
#print axioms greedyZero
#print axioms greedyLast
#print axioms secondChoice
#print axioms chooseOne
end Gap287.G41.Cells
