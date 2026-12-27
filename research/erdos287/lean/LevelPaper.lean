import LevelCubic
import LevelAdjacent
import LevelLimits

/-! Direct applications with the paper's specific multiplier.
The conclusions concern grid integrality before any trimming. -/

noncomputable section
namespace Gap287.G23.LevelClear
open Finset Five Real
open scoped Classical

namespace Cubic
variable {N p e : ℕ} {u : ℝ} {Z : ℕ → Prop}

theorem valuation (hp : p.Prime) (le : p ≤ N) : (D N).factorization p = E N p := by
  have nz : ∀ q ∈ N.primesLE, q^E N q ≠ 0 :=
    fun q hq => (pow_pos (Nat.mem_primesLE.mp hq).2.pos (E N q)).ne'
  rw [D,Nat.factorization_prod_apply nz,sum_eq_single_of_mem p (Nat.mem_primesLE.mpr ⟨le,hp⟩)]
  · exact Nat.factorization_pow_self hp
  · intro q hq ne
    simp [Nat.factorization_pow,(Nat.mem_primesLE.mp hq).2.factorization,Ne.symm ne]

theorem active_range (hp : p.Prime) (le : p ≤ N) :
    active N (D N) p (e+1) ↔ E N p < e+1 ∧ e+1 ≤ Nat.log p N := by
  rw [active_iff (positive N) hp,valuation hp le]

theorem clear (s : Scale (log N) u)
    (safe : ∀ n, short N (D N) u n → ¬ short N (D N) u (n+1)) :
    ∃ S, Extension N (D N) u (short N (D N) u) S :=
  free (basis s) safe

theorem consecutive (s : Scale (log N) u) (blocked : ¬ ∃ S, cover N (D N) u S) :
    ∃ n p r : ℕ, lo N u ≤ n ∧ n+1 ≤ N ∧ p ≠ r ∧
      Witness N (D N) u n p ∧ Witness N (D N) u (n+1) r :=
  neighbors (basis s) blocked

theorem packed (s : Scale (log N) u) (blocked : ¬ ∃ S, cover N (D N) u S)
    (data : Prescription N (D N) u Z) :
    Obstruction N (D N) u Z ∧
    bound N u (cutoff (log N) u) < (#(fixed N (D N) u Z):ℝ) ∧
    2*bound N u (cutoff (log N) u) < (#(omissions N u Z):ℝ) := by
  have fail := every_prescription (basis s) blocked data
  exact ⟨fail,fail.cost (basis s) data⟩

theorem sparse (s : Scale (log N) u) (data : Prescription N (D N) u Z)
    (low : (#(fixed N (D N) u Z):ℝ) ≤ bound N u (cutoff (log N) u) ∨
      (#(omissions N u Z):ℝ) ≤ 2*bound N u (cutoff (log N) u)) :
    ∃ S, Extension N (D N) u Z S :=
  extend_sparse (basis s) data low

end Cubic

end Gap287.G23.LevelClear
end
