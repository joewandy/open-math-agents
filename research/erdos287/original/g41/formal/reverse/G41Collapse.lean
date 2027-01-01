import G41Spread

/-! Polarization down to at most one non-binary coordinate. -/
namespace Gap287.G41.Reverse
set_option maxHeartbeats 4000000

noncomputable def bits (j k : ℕ) : List ℝ :=
  List.replicate j 1 ++ List.replicate k 0

private def ends (z : List ℝ) := ∀ a ∈ z, a = 0 ∨ a = 1

private lemma behind (a : ℝ) (u z : List ℝ) : (a::(u++z)).Perm (u++a::z) := by
  induction u with
  | nil => exact .refl _
  | cons b u ih => exact (List.Perm.swap _ _ _).trans (ih.cons b)

private lemma endsCube {z : List ℝ} (h : ends z) : cube z := by
  intro a ha
  rcases h a ha with rfl|rfl <;> norm_num

private lemma zeroFront (j k : ℕ) : ((0:ℝ)::bits j k).Perm (bits j (k+1)) := by
  rw [bits,bits,List.replicate_succ (n := k)]
  exact behind _ _ _

private lemma oneFront (j k : ℕ) : ((1:ℝ)::bits j k).Perm (bits (j+1) k) := by
  rw [bits,bits,List.replicate_succ]
  exact .refl _

private lemma canonical {z : List ℝ} (h : ends z) :
    ∃ j k, z.Perm (bits j k) := by
  induction z with
  | nil => exact ⟨0,0,.refl _⟩
  | cons a z ih =>
    obtain ⟨j,k,p⟩ := ih (fun b hb => h b (.tail _ hb))
    rcases h a (.head _) with rfl|rfl
    · exact ⟨j,k+1,(p.cons _).trans (zeroFront j k)⟩
    · exact ⟨j+1,k,(p.cons _).trans (oneFront j k)⟩

theorem bitsSum (j k : ℕ) : (bits j k).sum = j := by
  simp [bits,List.sum_replicate]

theorem bitsLength (j k : ℕ) : (bits j k).length = j+k := by
  simp [bits]

private lemma collapse {x : List ℕ} (g : good x) {u z : List ℝ} {s : ℝ}
    (a : 0 ≤ s ∧ s ≤ 1) (c : cube u) (e : ends z) :
    ∃ t : ℝ, ∃ w : List ℝ, (0 ≤ t ∧ t ≤ 1) ∧ ends w ∧
      w.length = u.length + z.length ∧ t+w.sum = s+u.sum+z.sum ∧
      assign x (s::(u++z)) ≤ assign x (t::w) := by
  induction u generalizing s z with
  | nil => exact ⟨s,z,a,e,by simp,by simp,le_rfl⟩
  | cons b u ih =>
    obtain ⟨bc,uc⟩ := cubeCons.mp c
    have v : cube (u++z) := by
      intro q hq
      exact (List.mem_append.mp hq).elim (uc q) (endsCube e q)
    obtain ⟨r,d,rh,dh,f,k⟩ := combine g v a bc
    have l : ends (d::z) := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl|m
      · exact dh
      · exact e q m
    obtain ⟨t,w,th,wh,hw,hb,hh⟩ := ih rh uc l
    refine ⟨t,w,th,wh,?_,?_,?_⟩
    · simp only [List.length_cons] at hw ⊢
      omega
    · simp only [List.sum_cons] at hb ⊢
      linarith
    · rw [List.cons_append]
      exact k.trans ((assignPerm ((behind d u z).cons r) x).le.trans hh)

private lemma uniqueInteger {a b : ℕ} {u v : ℝ} (au : 0 ≤ u) (bu : u < 1)
    (av : 0 ≤ v) (bv : v < 1) (e : u+a = b+v) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · have r : (a:ℝ)+1 ≤ b := by exact_mod_cast h
    linarith
  · exact h
  · have r : (b:ℝ)+1 ≤ a := by exact_mod_cast h
    linarith

/-- For fixed sum j+δ every assignment sum lies below its value at
j ones and all the remaining slots zero. -/
theorem binaryBound {x : List ℕ} (g : good x) {u : List ℝ} (c : cube u)
    {j : ℕ} {δ : ℝ} (lo : 0 ≤ δ) (hi : δ < 1) (h : u.sum = j+δ) :
    assign x u ≤ assign x (bits j (u.length-j)) := by
  cases u with
  | nil =>
    have a := uniqueInteger (a := 0) (b := j) (u := 0) le_rfl zero_lt_one lo hi (by simpa using h)
    subst j
    exact le_rfl
  | cons s u =>
    obtain ⟨a,b⟩ := cubeCons.mp c
    have e : ends [] := by simp [ends]
    obtain ⟨t,w,ta,we,hw,hb,k⟩ := collapse g a b e
    obtain ⟨i,r,p⟩ := canonical we
    have d := p.length_eq
    simp at hw
    rw [bitsLength] at d
    rw [p.sum_eq,bitsSum,List.sum_nil,add_zero] at hb
    rw [List.sum_cons] at h
    rw [List.append_nil] at k
    rcases ta.2.eq_or_lt with ht|ht
    · subst t
      have f := uniqueInteger (a := i+1) (b := j) (u := 0) le_rfl zero_lt_one lo hi
        (by push_cast; linarith)
      subst j
      have m : (s::u).length-(i+1) = r := by simp only [List.length_cons]; omega
      rw [m]
      exact k.trans_eq (assignPerm ((p.cons _).trans (oneFront i r)) x)
    · have f := uniqueInteger ta.1 ht lo hi (hb.trans h)
      subst j
      have m : (s::u).length-i = r+1 := by simp only [List.length_cons]; omega
      rw [m]
      exact (k.trans (decrease g (endsCube we) ta.1)).trans_eq
        (assignPerm ((p.cons _).trans (zeroFront i r)) x)

#print axioms bitsSum
#print axioms bitsLength
#print axioms binaryBound
end Gap287.G41.Reverse
