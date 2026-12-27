import LevelInduction
import FiveWideApplication

/-! Combine the induction with the unconditional one-level estimates.
No prime count, geometry or coverage assumptions remain. -/

noncomputable section
namespace Gap287.G23.LevelClear
open Finset Five Real
open scoped Classical

variable {N D : ℕ} {u : ℝ} {Z : ℕ → Prop} {S : Finset ℕ}

def cover (N D : ℕ) (u : ℝ) (S : Finset ℕ) :=
  S ⊆ interval N u ∧ grid D S ∧
  ∀ n, lo N u ≤ n → n+1 ≤ N → n ∈ S ∨ n+1 ∈ S

theorem Extension.covered (h : Extension N D u Z S) : cover N D u S :=
  ⟨h.inside,h.integral,h.meets⟩

theorem cover.requires (b : Basis N D u) (h : cover N D u S)
    (omitted : ∀ n, Z n → short N D u n)
    (keeps : ∀ n, short N D u n → (n ∈ S ↔ ¬ Z n)) : Prescription N D u Z := by
  refine ⟨omitted,?_,(b.start_iff h.1 keeps).mp (h.2.1.weaken (base_dvd ..))⟩
  intro n hn hs
  exact (h.2.2 n hn.1 hs.2.1).imp (keeps n hn).mp (keeps _ hs).mp

def bound (N : ℕ) (u K : ℝ) := K / (10^122 * ell (log N) * u^10 * (b (log N))^4)

def Obstruction (N D : ℕ) (u : ℝ) (Z : ℕ → Prop) :=
  ∃ p e : ℕ, ∃ h : Actual N p e u, active N D p (e+1) ∧
    ¬ h.level.Covers (active N D) Z ∧
    h.level.Packed (active N D) Z (bound N u (length N p e))

/-- Failure to extend this one prescription forces many adjacent
pairs with distinct sites and distinct bases for this same prescription. -/
theorem obstruction (b : Basis N D u) (data : Prescription N D u Z)
    (blocked : ¬ ∃ S, Extension N D u Z S) : Obstruction N D u Z := by
  have fail : ¬ AllLevels N D u Z := fun all => blocked (extend b data all)
  unfold AllLevels at fail
  push Not at fail
  obtain ⟨p,e,h,act,missing⟩ := fail
  exact ⟨p,e,h,act,missing,h.wide (data.compatible h) missing⟩

theorem cover_or_obstruction (b : Basis N D u) (data : Prescription N D u Z) :
    (∃ S, Extension N D u Z S) ∨ Obstruction N D u Z :=
  or_iff_not_imp_left.mpr (obstruction b data)

theorem every_prescription (b : Basis N D u) (blocked : ¬ ∃ S, cover N D u S)
    (data : Prescription N D u Z) : Obstruction N D u Z :=
  obstruction b data fun ⟨S,h⟩ => blocked ⟨S,h.covered⟩

/-- With no adjacent short sites, omit every short site and still
obtain an actual set on the D grid meeting all adjacent pairs. -/
theorem free (b : Basis N D u) (safe : ∀ n, short N D u n → ¬ short N D u (n+1)) :
    ∃ S, Extension N D u (short N D u) S := by
  apply extend b (Prescription.free safe)
  intro p e h _
  exact h.wide_free (Q := active N D) safe

theorem necessary_pair (b : Basis N D u) (blocked : ¬ ∃ S, cover N D u S) :
    ∃ n, short N D u n ∧ short N D u (n+1) := by
  by_contra! safe
  obtain ⟨S,h⟩ := free b safe
  exact blocked ⟨S,h.covered⟩

theorem basic_pair (s : Scale (log N) u) (blocked : ¬ ∃ S, cover N (basic N) u S) :
    ∃ n, short N (basic N) u n ∧ short N (basic N) u (n+1) :=
  necessary_pair (basic_basis s) blocked

end Gap287.G23.LevelClear
end
