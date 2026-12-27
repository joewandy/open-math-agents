import DirectMass
import LevelAdjacent

/-! Implications for the original conjecture. No uniform pair estimate is assumed. -/

noncomputable section
namespace Gap287.G23.Direct
open Finset Five LevelClear Real
open scoped Classical
variable {N : ℕ} {u : ℝ}

open EvenPower
variable {S V A J : Finset ℕ} {Z : ℕ → Prop}

theorem free (s : Scale (log N) u)
    (safe : ∀ n, short N (D N) u n → ¬ short N (D N) u (n+1)) :
    ∃ V, Completes N u (short N (D N) u) V := by
  obtain ⟨_, g⟩ := EvenPower.free s safe
  obtain ⟨V, _, v⟩ := complete s (fun _ h => h) g
  exact ⟨V, v⟩

theorem counterexample (s : Scale (log N) u)
    (safe : ∀ n, short N (D N) u n → ¬ short N (D N) u (n+1)) :
    Sequence287.Witness N := by
  obtain ⟨V, v⟩ := Direct.free s safe
  exact v.1.realize s

theorem sparse (s : Scale (log N) u) (data : Prescription N (D N) u Z)
    (low : (#(fixed N (D N) u Z):ℝ) ≤ bound N u (cutoff (log N) u) ∨
      (#(omissions N u Z):ℝ) ≤ 2*bound N u (cutoff (log N) u)) :
    ∃ V, Completes N u Z V := by
  obtain ⟨_, g⟩ := EvenPower.sparse s data low
  obtain ⟨V, _, v⟩ := complete s data.omitted g
  exact ⟨V, v⟩

theorem packed (s : Scale (log N) u) (data : Prescription N (D N) u Z)
    (blocked : ¬ ∃ V, Completes N u Z V) :
    Obstruction N (D N) u Z ∧
    bound N u (cutoff (log N) u) < (#(fixed N (D N) u Z):ℝ) ∧
    2*bound N u (cutoff (log N) u) < (#(omissions N u Z):ℝ) := by
  apply EvenPower.obstruction s data
  rintro ⟨S, g⟩
  obtain ⟨V, _, v⟩ := complete s data.omitted g
  exact blocked ⟨V, v⟩

theorem every_prescription (s : Scale (log N) u) (h : Sequence287.Conjecture)
    (data : Prescription N (D N) u Z) :
    Obstruction N (D N) u Z ∧
    bound N u (cutoff (log N) u) < (#(fixed N (D N) u Z):ℝ) ∧
    2*bound N u (cutoff (log N) u) < (#(omissions N u Z):ℝ) := by
  apply packed s data
  rintro ⟨_, v⟩
  exact v.1.refutes s h

def Consecutive (N : ℕ) (u : ℝ) : Prop :=
  ∃ n p r : ℕ, lo N u ≤ n ∧ n+1 ≤ N ∧ p ≠ r ∧
    Witness N (D N) u n p ∧ Witness N (D N) u (n+1) r

theorem consecutive (s : Scale (log N) u) (blocked : ¬ ∃ V, Exact N u V) :
    Consecutive N u := by
  have pair : ∃ n, short N (D N) u n ∧ short N (D N) u (n+1) := by
    by_contra h
    obtain ⟨V, v⟩ := Direct.free s (fun n a b => h ⟨n,a,b⟩)
    exact blocked ⟨V, v.1⟩
  obtain ⟨n, a, b⟩ := pair
  obtain ⟨p, hp⟩ := witness (EvenPower.basis s) a
  obtain ⟨r, hr⟩ := witness (EvenPower.basis s) b
  refine ⟨n, p, r, a.1, b.2.1, ?_, hp, hr⟩
  intro eq
  subst r
  exact hp.1.not_dvd_one ((Nat.dvd_add_iff_right hp.divides).mpr hr.divides)

theorem required (s : Scale (log N) u) (h : Sequence287.Conjecture) :
    Consecutive N u := by
  apply consecutive s
  rintro ⟨_, v⟩
  exact v.refutes s h

#print axioms free
#print axioms counterexample
#print axioms sparse
#print axioms packed
#print axioms every_prescription
#print axioms consecutive
#print axioms required
end Gap287.G23.Direct
end
