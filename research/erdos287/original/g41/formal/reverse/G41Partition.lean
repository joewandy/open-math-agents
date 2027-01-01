import G41Dissect
import G41Ordering

/-! Restrict every logarithmic exponent to the rough range. Each
ordered point selects exactly one half-open bin for each coordinate. -/
open scoped ENNReal
namespace Gap287.G41.Reverse
set_option maxHeartbeats 6000000

def rough (u : List ℝ) : Prop := ∀ v ∈ u, 4/68 ≤ v

noncomputable def labels (u : List ℝ) : List ℕ := u.map (fun v => ⌊68*v⌋₊)
noncomputable def inverses (u : List ℝ) : ℝ≥0∞ :=
  (u.map fun v => ENNReal.ofReal (1/v)).prod

theorem labelsLength (u : List ℝ) : (labels u).length = u.length := by simp [labels]

private lemma roughCons (v : ℝ) (u : List ℝ) : rough (v::u) ↔ 4/68 ≤ v ∧ rough u := by
  simp only [rough,List.forall_mem_cons]

theorem binIff {a : ℕ} (h : 4 ≤ a) (v : ℝ) :
    v ∈ exponentBin a ↔ 4/68 ≤ v ∧ ⌊68*v⌋₊ = a := by
  have k : (4:ℝ) ≤ a := by exact_mod_cast h
  rw [exponentBin,Set.mem_Ico,Nat.floor_eq_iff' (by omega : a ≠ 0)]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨_,p,q⟩
    exact ⟨by linarith,by linarith⟩

open scoped Classical in
theorem oneTile {x : List ℕ} (h : good x) (u : List ℝ) :
    tile x u = if rough u ∧ labels u = x then inverses u else 0 := by
  classical
  induction x generalizing u with
  | nil => cases u <;> simp [tile,rough,labels,inverses]
  | cons a x ih =>
    cases u with
    | nil => simp [tile,labels]
    | cons v u =>
      have p := h a (.head _)
      have k : good x := fun i m => h i (.tail _ m)
      have l : labels (v::u) = ⌊68*v⌋₊ :: labels u := rfl
      have d : inverses (v::u) = ENNReal.ofReal (1/v) * inverses u := rfl
      rw [tile,ih k,factor,Set.indicator,l,d]
      simp only [binIff p,roughCons,List.cons.injEq]
      split_ifs <;> first | rfl | simp_all

private lemma limits {u : List ℝ} (h : rough u) :
    good (labels u) ∧ ((labels u).sum:ℝ) ≤ 68*u.sum ∧
    68*u.sum ≤ (labels u).sum + (u.length:ℝ) ∧
    (u ≠ [] → 68*u.sum < (labels u).sum + (u.length:ℝ)) := by
  induction u with
  | nil => simp [labels,good]
  | cons v u ih =>
    obtain ⟨p,q⟩ := (roughCons _ _).mp h
    obtain ⟨g,a,b,_⟩ := ih q
    have e : 0 ≤ 68*v := by linarith
    have m := Nat.floor_le e
    have r : (68*v:ℝ) < ⌊68*v⌋₊ + (1:ℝ) := Nat.lt_floor_add_one _
    have n : 4 ≤ ⌊68*v⌋₊ := Nat.le_floor (by norm_num; linarith)
    rw [show labels (v::u) = ⌊68*v⌋₊ :: labels u by rfl]
    simp only [List.sum_cons,List.length_cons,Nat.cast_succ,Nat.cast_add]
    refine ⟨?_,by linarith,by linarith,fun _ => by linarith⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|f
    · exact n
    · exact g _ f

theorem labelBounds {u : List ℝ} (h : rough u) (l : 2 ≤ u.length)
    (lo : 1 ≤ u.sum) (hi : u.sum ≤ 1+0.0000000001) :
    good (labels u) ∧ 2 ≤ (labels u).length ∧ (labels u).sum ≤ 68 ∧
      68 < (labels u).sum + (labels u).length := by
  rw [labelsLength]
  obtain ⟨g,a,_,b⟩ := limits h
  refine ⟨g,l,?_,?_⟩
  · have z : ((labels u).sum:ℝ) < 69 := by linarith
    have : (labels u).sum < 69 := by exact_mod_cast z
    omega
  · have z := b (by rintro rfl; simp at l)
    have r : (68:ℝ) < (labels u).sum + (u.length:ℝ) := by linarith
    exact_mod_cast r

theorem labelledProfile {u : List ℝ} (h : rough u) (l : 2 ≤ u.length)
    (lo : 1 ≤ u.sum) (hi : u.sum ≤ 1+0.0000000001) :
    labels u ∈ orderedProfiles := by
  rw [orderedRange]
  exact labelBounds h l lo hi

noncomputable def orderedFactor (T : Book) (x : List ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((loss T x:ℝ)/(100000000 * x.length.factorial))

noncomputable def integrand (T : Book) (u : List ℝ) : ℝ≥0∞ := by
  classical
  exact if rough u then orderedFactor T (labels u) * inverses u else 0

theorem partitionPoint (T : Book) {u : List ℝ}
    (I : Finset (List ℕ))
    (a : ∀ x ∈ I, good x) (h : rough u → labels u ∈ I) :
    integrand T u = ∑ x ∈ I, orderedFactor T x * tile x u := by
  classical
  have e (x : List ℕ) (hx : x ∈ I) := oneTile (a x hx) u
  rw [integrand]
  by_cases p : rough u
  · rw [if_pos p,Finset.sum_eq_single_of_mem (labels u) (h p)]
    · rw [e _ (h p),if_pos ⟨p,rfl⟩]
    · intro y hy ne
      rw [e _ hy,if_neg (fun q => ne q.2.symm),mul_zero]
  · rw [if_neg p]
    symm
    apply Finset.sum_eq_zero
    intro y hy
    rw [e _ hy,if_neg (fun q => p q.1),mul_zero]

#print axioms labelsLength
#print axioms binIff
#print axioms oneTile
#print axioms labelBounds
#print axioms labelledProfile
#print axioms partitionPoint
end Gap287.G41.Reverse
