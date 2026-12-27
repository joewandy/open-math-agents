import LevelMultiplier

/-! Integrality for the actual rational mass, before and after adding
or deleting sites that divide the current multiplier. -/

noncomputable section
namespace Gap287.G23.LevelClear
open Finset Five Real
open scoped Classical

variable {N D M : ℕ} {u : ℝ} {Z : ℕ → Prop} {S T : Finset ℕ}

theorem grid.weaken (h : grid D S) (dv : D ∣ M) : grid M S := by
  obtain ⟨t,rfl⟩ := dv
  obtain ⟨z,hz⟩ := h
  refine ⟨t*z,?_⟩
  rw [Nat.cast_mul,mul_comm (D:ℚ),mul_assoc,hz,Int.cast_mul,Int.cast_natCast]

theorem grid.divisors (pos : 0 < M) (dv : ∀ n ∈ S, n ∣ M) : grid M S := by
  refine ⟨↑(∑ n ∈ S, M/n),?_⟩
  rw [mul_sum,Int.cast_natCast,Nat.cast_sum]
  apply sum_congr rfl
  intro n hn
  have nz : (n:ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos (dv n hn) pos).ne'
  rw [mul_one_div,div_eq_iff nz]
  exact_mod_cast (Nat.div_mul_cancel (dv n hn)).symm

theorem grid.iff_subset (sub : T ⊆ S) (cost : grid M (S \ T)) : grid M S ↔ grid M T := by
  obtain ⟨w,hw⟩ := cost
  have eq := sum_sdiff sub (f := fun n : ℕ => 1/(n:ℚ))
  unfold grid
  rw [← eq,mul_add,hw]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z-w,?_⟩
    rw [Int.cast_sub,← hz,add_sub_cancel_left]
  · rintro ⟨z,hz⟩
    exact ⟨w+z,by rw [Int.cast_add,hz]⟩

theorem Basis.start_iff (b : Basis N D u) (inside : S ⊆ interval N u)
    (keeps : ∀ n, short N D u n → (n ∈ S ↔ ¬ Z n)) :
    grid (enlarged N D u) S ↔ grid (enlarged N D u) (fixed N D u Z) := by
  have sub : fixed N D u Z ⊆ S := by
    intro n hn
    obtain ⟨_,sh,keep⟩ := mem_filter.mp hn
    exact (keeps n sh).mpr keep
  apply grid.iff_subset sub (grid.divisors b.enlarged_pos ?_)
  intro n hn
  obtain ⟨hs,hf⟩ := mem_sdiff.mp hn
  exact b.outside (inside hs) fun sh =>
    hf (mem_filter.mpr ⟨inside hs,sh,(keeps n sh).mp hs⟩)

theorem Extension.necessary (b : Basis N D u) (h : Extension N D u Z S)
    (omitted : ∀ n, Z n → short N D u n) : Prescription N D u Z := by
  refine ⟨omitted,?_,(b.start_iff h.inside h.keeps).mp
    (h.integral.weaken (base_dvd N D u))⟩
  intro n hn hs
  exact (h.meets n hn.1 hs.2.1).imp (h.keeps n hn).mp (h.keeps _ hs).mp

end Gap287.G23.LevelClear
end
