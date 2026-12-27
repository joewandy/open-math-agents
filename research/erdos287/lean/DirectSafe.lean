import DirectSize
import ReserveGoal
import EvenApplication
import TailScale

/-! The reserve sites and their two neighbors occur in the same selection. -/

noncomputable section
namespace Gap287.G23.Direct
open Finset Five LevelClear Real
open scoped Classical
variable {N : ℕ} {u : ℝ}

open EvenPower
variable {n : ℕ} {S A J : Finset ℕ} {Z : ℕ → Prop}

theorem short_nondiv (x : short N (D N) u n) : ¬ n ∣ Q N := by
  obtain ⟨_, _, _, _, ⟨_, ⟨_, nd⟩, _⟩, dv⟩ := x
  exact fun h => nd (dvd_trans dv (dvd_trans h (base N)))

theorem kept (g : Good N u Z S) (om : ∀ n, Z n → short N (D N) u n)
    (n : ℕ) (inside : n ∈ interval N u) (h : n ∣ Q N) : n ∈ S :=
  (g.2.2 n inside (Or.inl h)).mpr fun f => short_nondiv (om n f) h

theorem frame (s : Scale (log N) u) (r : Reserve.Supply N u A J) :
    Tail.Frame N (Reserve.limit N) (Reserve.scale N) A J := by
  refine ⟨r.primes, r.product, ?_, r.rows⟩
  intro n hn
  obtain ⟨_, _, low, high⟩ := r.sites n hn
  have := large_N s
  omega

theorem adjacent_kept (s : Scale (log N) u) (r : Reserve.Supply N u A J)
    (g : Good N u Z S) (om : ∀ n, Z n → short N (D N) u n)
    (n : ℕ) (hn : n ∈ A) (z : ℕ) (near : z+1=n ∨ n+1=z) : z ∈ S := by
  obtain ⟨even, _, low, high⟩ := r.sites n hn
  have top : 3 * lo N u ≤ N := by
    have : (3:ℝ) * lo N u ≤ N := by linarith [right s]
    exact_mod_cast this
  have big := large_N s
  have inside : z ∈ interval N u := mem_Icc.mpr (by omega)
  have odd : ¬ 2 ∣ z := by
    have := Nat.even_iff.mp even
    omega
  apply (g.2.2 z inside (Or.inr odd)).mpr
  intro hz
  obtain ⟨_, _, p, e, ⟨prime, _, lt⟩, dv⟩ := om z hz
  exact lt.not_ge (r.clear n hn z near p (e+1) prime dv)

theorem protected_sites (s : Scale (log N) u) (r : Reserve.Supply N u A J)
    (g : Good N u Z S) (om : ∀ n, Z n → short N (D N) u n) :
    ∀ n ∈ A, n-1 ∈ S ∧ n+1 ∈ S := by
  intro n hn
  have pos := ((frame s r).sizes n hn).1
  exact ⟨adjacent_kept s r g om n hn (n-1) (Or.inl (by omega)),
    adjacent_kept s r g om n hn (n+1) (Or.inr rfl)⟩

theorem enough (s : Scale (log N) u) (r : Reserve.Supply N u A J) :
    8 ≤ #A := by
  obtain ⟨b, two⟩ := Tail.numerics (large_log s)
  exact (frame s r).enough b two

theorem small_tail [NeZero (Q N)] (s : Scale (log N) u) (r : Reserve.Supply N u A J) :
    Center.tail (Q N) N A < 1 := by
  have nzr : NeZero (Reserve.limit N).lcmUpto := ⟨(Nat.lcmUpto_pos _).ne'⟩
  exact (frame s r).tail (Tail.numerics (large_log s)).1

#print axioms short_nondiv
#print axioms kept
#print axioms frame
#print axioms adjacent_kept
#print axioms protected_sites
#print axioms enough
#print axioms small_tail
end Gap287.G23.Direct
end
