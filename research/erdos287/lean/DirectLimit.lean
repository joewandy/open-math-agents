import DirectPair

/-! The cofactor bound and its location with no free parameters. -/

noncomputable section
namespace Gap287.G23.Direct
open Finset Five LevelClear Real
open scoped Classical
variable {N : ℕ} {u : ℝ}

open EvenPower
variable {S V A J : Finset ℕ} {Z : ℕ → Prop}

def limit (N : ℕ) : ℝ := 2*10^35*log N*log (log N)*log (log (log N))

def factorAt (N n p : ℕ) : Prop :=
  p.Prime ∧ ∃ e c : ℕ, n = p^(e+1)*c ∧ 0 < c ∧ (c:ℝ) < limit N ∧
    N / limit N < ((p^(e+1):ℕ):ℝ)

theorem factor_at {n p : ℕ} (s : Scale (log N) 1)
    (x : Witness N (EvenPower.D N) 1 n p) :
    factorAt N n p := by
  obtain ⟨pr, e, c, _, eq, cp, cut, low⟩ := x
  have high : cutoff (log N) 1 < limit N := unit_bound s
  refine ⟨pr, e, c, eq, cp, cut.trans high, ?_⟩
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left (Nat.cast_nonneg N)
    (EvenPower.basis s).cp high.le) low

theorem near_log (h : Sequence287.Conjecture) (n3 : 3 ≤ N)
    (deep : 300 ≤ log (log (log N))) :
    ∃ n p r : ℕ, ⌊(97/300:ℝ)*N⌋₊ ≤ n ∧ n+1 ≤ N ∧ p ≠ r ∧
      factorAt N n p ∧ factorAt N (n+1) r := by
  have s := unit_three n3 deep
  obtain ⟨n,p,r,a,b,c,v,w⟩ := required s h
  refine ⟨n, p, r, ?_, b, c, factor_at s v, factor_at s w⟩
  rwa [show (97/300:ℝ) = 1/3-0.01/1 by norm_num]

theorem absence (n3 : 3 ≤ N) (deep : 300 ≤ log (log (log N)))
    (no : ∀ n p r : ℕ, ⌊(97/300:ℝ)*N⌋₊ ≤ n → n+1 ≤ N → p ≠ r →
       factorAt N n p → ¬ factorAt N (n+1) r) :
    Sequence287.Witness N := by
  have s := unit_three n3 deep
  by_contra h
  have noExact : ¬ ∃ V, Exact N 1 V := by
    rintro ⟨V,v⟩
    exact h (v.realize s)
  obtain ⟨n,p,r,a,b,c,v,w⟩ := consecutive s noExact
  apply no n p r _ b c (factor_at s v) (factor_at s w)
  rwa [show (97/300:ℝ) = 1/3-0.01/1 by norm_num]

#print axioms factor_at
#print axioms near_log
#print axioms absence
end Gap287.G23.Direct
end
