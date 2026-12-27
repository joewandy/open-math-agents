import EvenDescent
import LevelLimits

/-! A cover on the 0.99 grid, starting from the one-level estimates
and retaining all short choices, all divisors of Q and all odd sites. -/

noncomputable section
namespace Gap287.G23.EvenPower
open Finset Five LevelClear Real
open scoped Classical

def Good (N : ℕ) (u : ℝ) (Z : ℕ → Prop) (T : Finset ℕ) :=
  cover N (Q N) u T ∧
  (∀ n, short N (D N) u n → (n ∈ T ↔ ¬ Z n)) ∧
  (∀ n ∈ interval N u, (n ∣ Q N ∨ ¬ 2 ∣ n) → (n ∈ T ↔ ¬ Z n))

variable {N : ℕ} {u : ℝ} {Z : ℕ → Prop} {S : Finset ℕ}

theorem Ready.good (r : Ready N u Z (Q N) S)
    (omitted : ∀ n, Z n → short N (D N) u n) : Good N u Z S := by
  refine ⟨⟨r.inside,r.integral,r.meets⟩,r.keeps,?_⟩
  intro n hn keep
  rcases keep with dv | odd
  · exact ⟨fun _ hz => excludes (dv.trans (base N)) (omitted n hz),fun _ => r.full n hn dv⟩
  · exact r.odd n hn odd

theorem clear (s : Scale (log N) u) (omitted : ∀ n, Z n → short N (D N) u n)
    (ext : Extension N (D N) u Z S) : ∃ T ⊆ S, Good N u Z T := by
  obtain ⟨T,sub,r⟩ := transfer s omitted ext
  exact ⟨T,sub,r.good omitted⟩

theorem free (s : Scale (log N) u)
    (safe : ∀ n, short N (D N) u n → ¬ short N (D N) u (n+1)) :
    ∃ T, Good N u (short N (D N) u) T := by
  obtain ⟨S,ext⟩ := LevelClear.free (basis s) safe
  obtain ⟨T,_,ok⟩ := clear s (fun _ h => h) ext
  exact ⟨T,ok⟩

theorem sparse (s : Scale (log N) u) (data : Prescription N (D N) u Z)
    (low : (#(fixed N (D N) u Z):ℝ) ≤ bound N u (cutoff (log N) u) ∨
      (#(omissions N u Z):ℝ) ≤ 2*bound N u (cutoff (log N) u)) :
    ∃ T, Good N u Z T := by
  obtain ⟨S,ext⟩ := LevelClear.extend_sparse (basis s) data low
  obtain ⟨T,_,ok⟩ := clear s data.omitted ext
  exact ⟨T,ok⟩

theorem obstruction (s : Scale (log N) u) (data : Prescription N (D N) u Z)
    (blocked : ¬ ∃ T, Good N u Z T) :
    Obstruction N (D N) u Z ∧
    bound N u (cutoff (log N) u) < (#(fixed N (D N) u Z):ℝ) ∧
    2*bound N u (cutoff (log N) u) < (#(omissions N u Z):ℝ) := by
  have fail : ¬ ∃ S, Extension N (D N) u Z S := by
    rintro ⟨S,ext⟩
    obtain ⟨T,_,ok⟩ := clear s data.omitted ext
    exact blocked ⟨T,ok⟩
  have lack := LevelClear.obstruction (basis s) data fail
  exact ⟨lack,lack.cost (basis s) data⟩

end Gap287.G23.EvenPower
end
