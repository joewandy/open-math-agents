import Signed

/-! Sharpness of the simultaneous restriction at a common minimum and maximum.
These are exact lists. The constructions allow large gaps. -/

namespace Gap287.G23a.Linear
open Finset

def Realises (M n : ℕ) : Prop :=
  ∃ S : Finset ℕ, 2 ∈ S ∧ M ∈ S ∧ n ∈ S ∧ (∀ i ∈ S, 2 ≤ i ∧ i ≤ M) ∧ mass S = 1

/-- A common prefix has deficit 1/(4r). At the next step the same deficit
can be met by either of two triples, both of which end at 28r. -/
theorem prefix_exists (j : ℕ) :
    ∃ S : Finset ℕ, 2 ∈ S ∧ (∀ i ∈ S, 2 ≤ i ∧ i < 6 * 7^j) ∧
      mass S + 1 / (4 * ((7^j : ℕ) : ℝ)) = 1 := by
  induction j with
  | zero =>
    refine ⟨{2,4},by simp,?_,by norm_num [mass]⟩
    simp
  | succ j ih =>
    obtain ⟨S,two,inside,one⟩ := ih
    let r := 7^j
    have pos : 0 < r := pow_pos (by decide) _
    have h7 : 7*r ∉ S := fun h => by have := (inside _ h).2; unfold r at *; omega
    have h14 : 14*r ∉ insert (7*r) S := by
      simp only [mem_insert,not_or]
      exact ⟨by omega,fun h => by have := (inside _ h).2; unfold r at *; omega⟩
    rw [pow_succ]
    refine ⟨insert (14*r) (insert (7*r) S),by simp [two],?_,?_⟩
    · intro i hi
      simp only [mem_insert] at hi
      change 2 ≤ i ∧ i < 6 * (r*7)
      rcases hi with rfl|rfl|h
      · omega
      · omega
      · have bounds : 2 ≤ i ∧ i < 6*r := inside i h
        omega
    · have rp : (0:ℝ) < r := by exact_mod_cast pos
      change mass S + 1 / (4 * (r:ℝ)) = 1 at one
      rw [mass,sum_insert h14,sum_insert h7]
      change 1 / (↑(14*r:ℕ) : ℝ) + (1 / ↑(7*r:ℕ) + mass S) +
        1 / (4 * ↑(r*7:ℕ)) = 1
      refine Eq.trans ?_ one
      push_cast
      field_simp
      ring

theorem finish_triple {r a b : ℕ} {S : Finset ℕ} (rp : 0 < r)
    (two : 2 ∈ S) (inside : ∀ i ∈ S, 2 ≤ i ∧ i < 6*r)
    (one : mass S + 1 / (4 * (r:ℝ)) = 1)
    (ha : 6*r ≤ a) (hab : a < b) (hb : b < 28*r)
    (eq : 1 / (28 * (r:ℝ)) + 1 / b + 1 / a = 1 / (4 * (r:ℝ))) :
    Realises (28*r) b := by
  have out (n : ℕ) (h : 6*r ≤ n) : n ∉ S := fun mem => (inside n mem).2.not_ge h
  have no1 := out a ha
  have no2 : b ∉ insert a S := by simp [hab.ne',out b (by omega)]
  have no3 : 28*r ∉ insert b (insert a S) := by
    simp [hb.ne',(hab.trans hb).ne',out (28*r) (by omega)]
  refine ⟨insert (28*r) (insert b (insert a S)),by simp [two],by simp,by simp,?_,?_⟩
  · intro i hi
    simp only [mem_insert] at hi
    rcases hi with rfl|rfl|rfl|h
    · omega
    · omega
    · omega
    · have := inside _ h
      omega
  · rw [mass,sum_insert no3,sum_insert no2,sum_insert no1]
    push_cast
    unfold mass at one
    linarith only [eq,one]

theorem both_separately (e : ℕ) (he : 0 < e) :
    Realises (4 * 7^e) (2 * 7^e) ∧ Realises (4 * 7^e) (3 * 7^e) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  obtain ⟨S,two,inside,one⟩ := prefix_exists j
  let r := 7^j
  have pos : 0 < r := pow_pos (by decide) _
  have rp : (0:ℝ) < r := by exact_mod_cast pos
  rw [pow_succ,show 4*(7^j*7) = 28*r by unfold r; ring,
      show 2*(7^j*7) = 14*r by unfold r; ring,
      show 3*(7^j*7) = 21*r by unfold r; ring]
  constructor
  · refine finish_triple (a:=7*r) pos two inside one (by omega) (by omega) (by omega) ?_
    push_cast
    field_simp
    ring
  · refine finish_triple (a:=6*r) pos two inside one (by omega) (by omega) (by omega) ?_
    push_cast
    field_simp
    ring

/-- There is no conflict between choosing either denominator individually
and summing to one, even at common endpoints. Together they are impossible. -/
theorem separate_not_joint (e : ℕ) (he : 0 < e) :
    Realises (4 * 7^e) (2 * 7^e) ∧ Realises (4 * 7^e) (3 * 7^e) ∧
    ∀ S : Finset ℕ, mass S = 1 → (∀ i ∈ S, 0 < i ∧ i ≤ 4 * 7^e) →
      ¬ (2 * 7^e ∈ S ∧ 3 * 7^e ∈ S) := by
  obtain ⟨x,y⟩ := both_separately e he
  refine ⟨x,y,?_⟩
  rintro S one rng ⟨a,b⟩
  have pos : 0 < 7^e := pow_pos (by decide) _
  exact seven he one (fun i h => (rng i h).1)
    (fun i h => by have := (rng i h).2; omega) a b

#print axioms prefix_exists
#print axioms finish_triple
#print axioms both_separately
#print axioms separate_not_joint
end Gap287.G23a.Linear
