import DirectSafe
import ReserveSupply
import ThinExact
import Sequence287

/-! A common set with exact reciprocal mass, and the corresponding sorted sequence. -/

noncomputable section
namespace Gap287.G23.Direct
open Finset Five LevelClear Real
open scoped Classical
variable {N : ℕ} {u : ℝ}

open EvenPower
variable {S V A J : Finset ℕ} {Z : ℕ → Prop}

def Exact (N : ℕ) (u : ℝ) (V : Finset ℕ) : Prop :=
  V ⊆ interval N u ∧ Center.mass V = 1 ∧
  ∀ n, lo N u ≤ n → n+1 ≤ N → n ∈ V ∨ n+1 ∈ V

def Completes (N : ℕ) (u : ℝ) (Z : ℕ → Prop) (V : Finset ℕ) : Prop :=
  Exact N u V ∧ (∀ n, short N (D N) u n → (n ∈ V ↔ ¬ Z n)) ∧
    ∀ n ∈ interval N u, ¬ 2 ∣ n → (n ∈ V ↔ ¬ Z n)

theorem Exact.realize (s : Scale (log N) u) (h : Exact N u V) :
    Sequence287.Witness N :=
  Sequence287.realize (room s).1 (room s).2 h.1 h.2.1 h.2.2

theorem Exact.refutes (s : Scale (log N) u) (h : Exact N u V) :
    ¬ Sequence287.Conjecture :=
  Sequence287.refute (h.realize s)

theorem valid_completes (g : Good N u Z S)
    (r : Thinning.valid (lo N u) N (Q N) S V) :
    Completes N u Z V := by
  refine ⟨⟨r.1.trans g.1.1, r.2.1, r.2.2.1⟩, ?_, ?_⟩
  · intro n x
    exact ⟨fun vn => (g.2.1 n x).mp (r.1 vn),
      fun keep => r.2.2.2 n ((g.2.1 n x).mpr keep) (Or.inl (short_nondiv x))⟩
  · intro n inside odd
    have keep := g.2.2 n inside (Or.inr odd)
    have notEven : ¬ Even n := by
      intro e
      have := Nat.even_iff.mp e
      omega
    exact ⟨fun vn => keep.mp (r.1 vn),
      fun ok => r.2.2.2 n (keep.mpr ok) (Or.inr (Or.inl notEven))⟩

theorem grid_mass (g : Good N u Z S) :
    ∃ z : ℤ, (Q N:ℚ)*Center.mass S = z := by
  simpa only [grid, one_div, Center.mass] using g.1.2.1

theorem complete (s : Scale (log N) u) (om : ∀ n, Z n → short N (D N) u n)
    (g : Good N u Z S) : ∃ V ⊆ S, Completes N u Z V := by
  have nzq : NeZero (Q N) := ⟨(qpos N).ne'⟩
  have nzd : NeZero (DivisorLoss.limit N).lcmUpto := ⟨(Nat.lcmUpto_pos _).ne'⟩
  obtain ⟨A, J, r⟩ := Reserve.supply s
  obtain ⟨V, v⟩ := Thinning.thin_valid (large_log s) (left s) (right s)
    g.1.1 (kept g om) g.1.2.2 (grid_mass g) r.sites (protected_sites s r g om)
    r.size (enough s r) (small_tail s r)
  exact ⟨V, v.1, valid_completes g v⟩

#print axioms Exact.realize
#print axioms Exact.refutes
#print axioms valid_completes
#print axioms grid_mass
#print axioms complete
end Gap287.G23.Direct
end
