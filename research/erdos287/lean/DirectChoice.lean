import DirectLimit
import ChoiceExact

/-! One compatible extension gives a family of exact representations. -/

noncomputable section
namespace Gap287.G23.Direct
open Finset Five LevelClear Real
open scoped Classical
variable {N : ℕ} {u : ℝ}

open EvenPower
variable {S V A J : Finset ℕ} {Z : ℕ → Prop}

def Many (N : ℕ) (u : ℝ) (Z : ℕ → Prop) :=
  ∃ F : Finset (Finset ℕ), 2^(N/100) ≤ #F ∧ ∀ V ∈ F, Completes N u Z V

theorem rich (s : Scale (log N) u) (om : ∀ n, Z n → short N (D N) u n)
    (g : Good N u Z S) : Many N u Z := by
  have nzq : NeZero (Q N) := ⟨(qpos N).ne'⟩
  have nzd : NeZero (DivisorLoss.limit N).lcmUpto := ⟨(Nat.lcmUpto_pos _).ne'⟩
  obtain ⟨A, J, r⟩ := Reserve.supply s
  have count := Thinning.choose_count (large_log s) (left s) (right s)
    g.1.1 (kept g om) g.1.2.2 (grid_mass g) r.sites (protected_sites s r g om)
    r.size (enough s r) (small_tail s r)
  refine ⟨_, count, ?_⟩
  intro V v
  exact valid_completes g (mem_filter.mp v).2

theorem rich_or_packed (s : Scale (log N) u) (data : Prescription N (D N) u Z) :
    Many N u Z ∨ (Obstruction N (D N) u Z ∧
    bound N u (cutoff (log N) u) < (#(fixed N (D N) u Z):ℝ) ∧
    2*bound N u (cutoff (log N) u) < (#(omissions N u Z):ℝ)) := by
  by_cases h : ∃ S, Good N u Z S
  · obtain ⟨S,g⟩ := h
    exact Or.inl (rich s data.omitted g)
  exact Or.inr (EvenPower.obstruction s data h)

theorem rich_free (s : Scale (log N) u)
    (safe : ∀ n, short N (D N) u n → ¬ short N (D N) u (n+1)) :
    Many N u (short N (D N) u) := by
  obtain ⟨S,g⟩ := EvenPower.free s safe
  exact rich s (fun _ x => x) g

theorem rich_or_pair (s : Scale (log N) u) :
    Many N u (short N (D N) u) ∨ Consecutive N u := by
  apply or_iff_not_imp_right.mpr
  intro no
  apply rich_free s
  intro n a b
  obtain ⟨p, hp⟩ := witness (EvenPower.basis s) a
  obtain ⟨r, hr⟩ := witness (EvenPower.basis s) b
  refine no ⟨n, p, r, a.1, b.2.1, ?_, hp, hr⟩
  intro eq
  subst r
  exact hp.1.not_dvd_one ((Nat.dvd_add_iff_right hp.divides).mpr hr.divides)

theorem either (n3 : 3 ≤ N) (deep : 300 ≤ log (log (log N))) :
    (∃ F : Finset (Finset ℕ), 2^(N/100) ≤ #F ∧
      ∀ V ∈ F, V ⊆ Icc ⌊(97/300:ℝ)*N⌋₊ N ∧ (∑ n ∈ V, (n:ℚ)⁻¹) = 1 ∧
        ∀ n, ⌊(97/300:ℝ)*N⌋₊ ≤ n → n+1 ≤ N → n ∈ V ∨ n+1 ∈ V) ∨
    (∃ n p r : ℕ, ⌊(97/300:ℝ)*N⌋₊ ≤ n ∧ n+1 ≤ N ∧ p ≠ r ∧
      factorAt N n p ∧ factorAt N (n+1) r) := by
  have s := unit_three n3 deep
  rw [show (97/300:ℝ) = 1/3-0.01/1 by norm_num]
  rcases rich_or_pair s with ⟨F, count, all⟩ | ⟨n,p,r,a,b,c,v,w⟩
  · exact Or.inl ⟨F, count, fun V hV => (all V hV).1⟩
  exact Or.inr ⟨n, p, r, a, b, c, factor_at s v, factor_at s w⟩

#print axioms rich
#print axioms rich_or_packed
#print axioms rich_free
#print axioms rich_or_pair
#print axioms either
end Gap287.G23.Direct
end
