import G41Binding
import G41Ordering

/-! Counts and correction bounds, with the same objective as the
placement theorem and no positivity assumption on the individual rows. -/
namespace Gap287.G41.Reverse
set_option maxHeartbeats 6000000

def negative (x : List ℕ) : Bool := decide (Cells.score x < 0)

private lemma faceCount (xs : List (List ℕ)) :
    xs.length = (xs.filter face).length + (xs.filter inside).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : face x <;> simp [inside,h] at ih ⊢ <;> omega

private lemma lossCount (xs : List (List ℕ)) :
    (xs.filter negative).length =
      (xs.filter (contributing Cells.table face)).length +
      (xs.filter (contributing Cells.table inside)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e : negative x = decide (0 < loss Cells.table x) := by
      simp [negative,signedNegative]
    rw [List.filter_cons,List.filter_cons,List.filter_cons,e]
    cases a : face x <;> cases b : decide (0 < loss Cells.table x) <;>
      simp [contributing,inside,a,b] at ih ⊢ <;> omega

theorem signedCounts (h : (profiles.map (accounted Cells.table)).sum = stated) :
    profiles.length = 151788 ∧ (profiles.filter negative).length = 43925 ∧
    (profiles.filter face).length = 31498 ∧
    (profiles.filter inside).length = 120290 ∧
    (profiles.filter (contributing Cells.table face)).length = 8891 ∧
    (profiles.filter (contributing Cells.table inside)).length = 35034 := by
  obtain ⟨a,b,c,d,_⟩ := readout h
  exact ⟨by rw [faceCount,a,b],by rw [lossCount,c,d],a,b,c,d⟩

private lemma atLeastTwo {x : List ℕ} (lo : 68 < x.sum+x.length) (e : Cells.score x < 0) :
    2 ≤ x.length := by
  cases x with
  | nil => simp at lo
  | cons a x =>
    cases x with
    | nil =>
      simp only [List.sum_singleton,List.length_singleton] at lo
      rw [(Cells.primeScore (show 17 ≤ a by omega)).1] at e
      omega
    | cons => simp

theorem signedGuard (h : (profiles.map (accounted Cells.table)).sum = stated)
    {x : List ℕ} (g : good x) (lo : 68 < x.sum+x.length) (hi : x.sum ≤ 68)
    (neg : Cells.score x < 0) :
    4 ≤ x.length ∧ x.length ≤ 17 ∧ Cells.correction x ≤ 312302848295 ∧
    ∃ i ∈ x, (∀ j ∈ x, i ≤ j) ∧ 4 ≤ i ∧ i ≤ 14 := by
  obtain ⟨y,p,s⟩ := sortedRep x
  have a := atLeastTwo lo neg
  have m : y ∈ profiles := fullRange.mpr
    ⟨s,goodPerm p g,p.length_eq ▸ a,p.sum_eq ▸ hi,by rwa [← p.sum_eq,← p.length_eq]⟩
  have n := (signedNegative x).mpr neg
  have l := lossPerm Cells.table p
  obtain ⟨k,b⟩ := rangeGuard (readout h).2.2.2.2 m (l ▸ n)
  have r := Cells.lowerSum g
  rw [← p.length_eq] at k
  rw [← l] at b
  exact ⟨k,by omega,by rw [← signedLoss]; exact_mod_cast b,Cells.negativeMinimum g lo hi neg⟩

theorem peakProfile : List.replicate 17 4 ∈ profiles := by
  apply fullRange.mpr
  decide +kernel

#print axioms signedCounts
#print axioms signedGuard
#print axioms peakProfile
end Gap287.G41.Reverse
