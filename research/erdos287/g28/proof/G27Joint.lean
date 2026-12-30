import G27Endpoint

/-!
One subset carries all specified decisions. Arbitrary further conditions
on this subset can include both endpoints of a protected contact.
-/
namespace Gap287.G27
open Finset

def chosenOn (R S : Finset ℕ) : Finset ℕ :=
  S.filter (fun n => ∃ q ∈ R, q ∣ n)

theorem chosenOn_valid {M : ℕ} {R F S : Finset ℕ}
    (sites : patternOn M R F) (valid : realizes M R F S) : chosenOn R S = F := by
  ext n
  rw [chosenOn,mem_filter]
  exact ⟨fun h => (valid.2.2.2 n h.2).mp h.1,
    fun h => ⟨(valid.2.2.2 n (sites n h).2.2).mpr h,(sites n h).2.2⟩⟩

theorem jointProjection {M : ℕ} {R : Finset ℕ}
    (big : 2^17000 ≤ M) (rows : shortRows M R) (P : Finset ℕ → Prop) :
    (∃ S, M ∈ S ∧ (∀ n ∈ S, 2 ≤ n ∧ n ≤ M) ∧ rs S = 1 ∧ P (chosenOn R S)) ↔
      endpointTest M ∧ ∃ F, patternOn M R F ∧
        (∀ q ∈ R, ¬q ∣ (rs (F.filter (fun n => q ∣ n))).den) ∧
        (marked R M → M ∈ F) ∧ P F := by
  have base := shortLarge big rows
  constructor
  · rintro ⟨S,last,bounds,unit,hP⟩
    refine ⟨needEndpoint last bounds unit,chosenOn R S,?_,?_,
      fun mark => mem_filter.mpr ⟨last,mark⟩,hP⟩
    · intro n hn
      obtain ⟨h,d⟩ := mem_filter.mp hn
      exact ⟨(bounds n h).1,(bounds n h).2,d⟩
    intro q hq
    obtain ⟨p,i,hp,hi,rfl⟩ := (base q hq).2
    have eq : (chosenOn R S).filter (fun n => p^i ∣ n) =
        S.filter (fun n => p^i ∣ n) := by
      ext n
      simp only [chosenOn,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,_,hq,h.2⟩,h.2⟩⟩
    rw [eq]
    apply (powerRowLocal hp _).mp
    change ¬p^i ∣ (rs S).den
    rw [unit,Rat.den_one]
    exact fun h => (one_lt_pow₀ hp.one_lt hi.ne').not_ge (Nat.le_of_dvd (by decide) h)
  rintro ⟨test,F,sites,each,agree,hP⟩
  obtain ⟨S,h,last⟩ := (endpointProjection big rows sites).mpr
    ⟨(rowwise base).mpr each,agree,test⟩
  exact ⟨S,last,h.2.1,h.2.2.1,(chosenOn_valid sites h).symm ▸ hP⟩

/-- Specialising to no prescribed rows gives a test at one power of M.
The separate result with prescribed rows is what allows joint constraints. -/
theorem maximumCriterion {M : ℕ} (big : 2^17000 ≤ M) :
    (∃ S, 2 ∈ S ∧ M ∈ S ∧ (∀ n ∈ S, 2 ≤ n ∧ n ≤ M) ∧ rs S = 1) ↔ endpointTest M := by
  constructor
  · rintro ⟨S,_,last,bounds,unit⟩
    exact needEndpoint last bounds unit
  intro test
  have rows : shortRows M ∅ := by simp [shortRows]
  have sites : patternOn M ∅ ∅ := by simp [patternOn]
  obtain ⟨S,h,last⟩ := (endpointProjection big rows sites).mpr
    ⟨by simp [cancels],by simp [marked],test⟩
  exact ⟨S,h.1,last,h.2.1,h.2.2.1⟩

#print axioms chosenOn_valid
#print axioms jointProjection
#print axioms maximumCriterion
end Gap287.G27
