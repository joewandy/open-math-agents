import G41Partition

/-! The original ordered integral, without assuming a length bound or
a restriction to a tested subset of profiles. -/
open scoped ENNReal
namespace Gap287.G41.Reverse
set_option maxHeartbeats 6000000

/-- n counts the free coordinates. The list length is n+1 and the
integrand includes division by (n+1)!. -/
noncomputable def continuousNu (T : Book) (t : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, if 1 ≤ n then alphaSlice n t (integrand T) else 0

private def dimension (x : List ℕ) := x.length-1

private lemma allowed {x : List ℕ} (g : good x) (a : 2 ≤ x.length) (b : x.sum ≤ 68) :
    dimension x ∈ Finset.Icc 1 16 := by
  have z (y : List ℕ) (k : good y) : 4*y.length ≤ y.sum := by
    induction y with
    | nil => simp
    | cons i y ih =>
      have p := k i (.head _)
      have q := ih (fun j hj => k j (.tail _ hj))
      rw [List.length_cons,List.sum_cons]
      omega
  have r := z x g
  rw [dimension,Finset.mem_Icc]
  omega

private lemma atLength (T : Book) {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001)
    (A : Finset (List ℕ)) (cover : ∀ x, x ∈ A ↔ good x ∧ 2 ≤ x.length ∧ x.sum ≤ 68 ∧ 68 < x.sum+x.length)
    (n : ℕ) (a : 1 ≤ n) :
    alphaSlice n t (integrand T) =
    ∑ x ∈ A with dimension x = n, orderedPiece T t x := by
  let I := A.filter fun x => dimension x = n
  have g (x : List ℕ) (m : x ∈ I) := (cover x).mp (Finset.mem_filter.mp m).1
  have l : ∀ x ∈ I, x.length = n+1 := by
    intro x m
    have k := (Finset.mem_filter.mp m).2
    have b := (g x m).2.1
    unfold dimension at k
    omega
  refine Eq.trans ?_ (finiteBoxes n t I (fun x => x) (orderedFactor T) l)
  apply alphaCongr
  intro u lu su
  apply partitionPoint _ _ (fun x m => (g x m).1)
  intro h
  have z := labelBounds h (by omega) (by rwa [su]) (by rwa [su])
  exact Finset.mem_filter.mpr ⟨(cover _).mpr z,by rw [dimension,labelsLength,lu,Nat.add_sub_cancel]⟩

private lemma continuousFinite (T : Book) {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001)
    (A : Finset (List ℕ)) (cover : ∀ x, x ∈ A ↔ good x ∧ 2 ≤ x.length ∧ x.sum ≤ 68 ∧ 68 < x.sum+x.length) :
    continuousNu T t = ∑ x ∈ A, orderedPiece T t x := by
  have r : ∀ x ∈ A, dimension x ∈ Finset.Icc 1 16 := by
    intro x hx
    obtain ⟨g,a,b,_⟩ := (cover x).mp hx
    exact allowed g a b
  rw [continuousNu,tsum_eq_sum (s := Finset.Icc 1 16)]
  · refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to r (orderedPiece T t))
    apply Finset.sum_congr rfl
    intro n hn
    have p := (Finset.mem_Icc.mp hn).1
    rw [if_pos p,atLength T lo hi A cover n p]
  · intro n hn
    split
    · rename_i a
      rw [atLength T lo hi A cover n a]
      apply Finset.sum_eq_zero
      intro x hx
      obtain ⟨z,d⟩ := Finset.mem_filter.mp hx
      exact (hn (d ▸ r x z)).elim
    · rfl

theorem continuousFormula (T : Book) {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001) :
    continuousNu T t = nu T t := by
  rw [← orderedFormula T lo hi,orderedFinite T lo hi]
  exact continuousFinite T lo hi orderedProfiles fun _ => orderedRange

theorem continuousBound {T : Book} (h : (profiles.map (accounted T)).sum = stated)
    {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001) :
    continuousNu T t < ENNReal.ofReal 0.035254 := by
  rw [continuousFormula T lo hi]
  exact reversedBound h lo hi

#print axioms continuousFormula
#print axioms continuousBound
end Gap287.G41.Reverse
