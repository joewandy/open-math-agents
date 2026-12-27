import EvenResidue

/-! Maintain all current divisors and the full original prescription.
Every new hole is even and has both neighbours on the permanent grid. -/

noncomputable section
namespace Gap287.G23.EvenPower
open Finset Five LevelClear Real
open scoped Classical

structure Ready (N : ℕ) (u : ℝ) (Z : ℕ → Prop) (M : ℕ) (S : Finset ℕ) : Prop where
  inside : S ⊆ interval N u
  integral : grid M S
  meets : ∀ n, lo N u ≤ n → n+1 ≤ N → n ∈ S ∨ n+1 ∈ S
  full : ∀ n ∈ interval N u, n ∣ M → n ∈ S
  keeps : ∀ n, short N (D N) u n → (n ∈ S ↔ ¬ Z n)
  odd : ∀ n ∈ interval N u, ¬ 2 ∣ n → (n ∈ S ↔ ¬ Z n)
  ends : ∀ n ∈ interval N u, (n = lo N u ∨ n = N) → (n ∈ S ↔ ¬ Z n)

structure Removed (N : ℕ) (u : ℝ) (M M' n : ℕ) : Prop where
  inside : lo N u < n ∧ n < N
  even : 2 ∣ n
  prior : n ∣ M
  lost : ¬ n ∣ M'
  left : n-1 ∣ Q N
  right : n+1 ∣ Q N

variable {N M M' n : ℕ} {u : ℝ} {Z : ℕ → Prop} {S T : Finset ℕ}

theorem excludes (dv : n ∣ D N) : ¬ short N (D N) u n := by
  rintro ⟨_,_,p,e,⟨_,act,_⟩,div⟩
  exact act.2 (div.trans dv)

theorem initial (omitted : ∀ n, Z n → short N (D N) u n)
    (ext : Extension N (D N) u Z S) : Ready N u Z (D N) S := by
  refine ⟨ext.inside,ext.integral,ext.meets,?_,ext.keeps,?_,ext.ends⟩
  · intro n hn dv
    exact (ext.preserves n hn (Or.inl dv)).mpr (fun hz => excludes dv (omitted n hz))
  · exact fun n hn odd => ext.preserves n hn (Or.inr odd)

theorem Ready.remove (r : Ready N u Z M S) (top : M ∣ D N) (red : M' ∣ M)
    (low : Q N ∣ M') (step : grid M' (S \ T)) (gone : ∀ n ∈ T, Removed N u M M' n) :
    Ready N u Z M' (S \ T) := by
  have full : ∀ n ∈ interval N u, n ∣ M' → n ∈ S \ T := by
    intro n hn dv
    exact mem_sdiff.mpr ⟨r.full n hn (dv.trans red),fun hit => (gone n hit).lost dv⟩
  have stay : ∀ n, (n ∈ S ↔ ¬ Z n) → n ∉ T → (n ∈ S \ T ↔ ¬ Z n) := by
    intro n eq safe
    rw [mem_sdiff,and_iff_left safe,eq]
  refine ⟨sdiff_subset.trans r.inside,step,?_,full,?_,?_,?_⟩
  · intro n hn top'
    by_cases a : n ∈ T
    · exact Or.inr (full _ (mem_Icc.mpr ⟨by omega,top'⟩) ((gone _ a).right.trans low))
    by_cases b : n+1 ∈ T
    · exact Or.inl (full _ (mem_Icc.mpr ⟨hn,by omega⟩) ((gone _ b).left.trans low))
    exact (r.meets n hn top').imp (fun x => mem_sdiff.mpr ⟨x,a⟩)
      (fun x => mem_sdiff.mpr ⟨x,b⟩)
  · intro n sh
    exact stay n (r.keeps n sh) fun hit => excludes ((gone n hit).prior.trans top) sh
  · intro n hn odd
    exact stay n (r.odd n hn odd) fun hit => odd (gone n hit).even
  · intro n hn ends
    refine stay n (r.ends n hn ends) fun hit => ?_
    have := (gone n hit).inside
    omega

end Gap287.G23.EvenPower
end
