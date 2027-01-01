import G41HBProjection

/-! Restrict to actual inner labels and reduce their targets modulo a
divisor. Empty fibres cost zero and impose no condition on that divisor. -/
noncomputable section
namespace Gap287.G41.HB.Shifts
open Finset Real
open scoped Classical
set_option maxHeartbeats 2100000

variable {J : Type*} {i d : ℕ} {b : Forms} {v : ℝ}

theorem projectedCount (h : Marked.Height b.k v) (dp : 0 < d)
    (T : Finset J) (r c : J → ℕ)
    (sq : ∀ j ∈ T, Squarefree (r j))
    (rank : ∀ j ∈ T, ((r j).primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ))
    (root : ∀ j ∈ T, ∀ p ∈ (r j).primeFactors, ∃ t ∈ range b.k,
      c j + b.h t ≡ b.h i [MOD p]) :
    (((T.filter fun j => d ∣ r j).image fun j => c j % d).card:ℝ) ≤ exp (v^(0.038:ℝ)) := by
  by_cases ht : (T.filter fun j => d ∣ r j).Nonempty
  · obtain ⟨j,hj⟩ := ht
    obtain ⟨hj,dj⟩ := mem_filter.mp hj
    have z := sq j hj
    have rankd := rankDvd (Nat.pos_of_ne_zero z.ne_zero) dj (rank j hj)
    apply rootCost (i:=i) h dp (z.squarefree_of_dvd dj) rankd
    · intro a ha
      obtain ⟨y,_,rfl⟩ := mem_image.mp ha
      exact Nat.mod_lt _ dp
    intro a ha p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨hy,dy⟩ := mem_filter.mp hy
    obtain ⟨prime,dvd,-⟩ := Nat.mem_primeFactors.mp hp
    have py : p ∈ (r y).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨prime,dvd.trans dy,(sq y hy).ne_zero⟩
    obtain ⟨t,ht,e⟩ := root y hy p py
    have red : c y % d ≡ c y [MOD d] := Nat.mod_mod _ _
    exact ⟨t,ht,((red.of_dvd dvd).add_right (b.h t)).trans e⟩
  rw [not_nonempty_iff_eq_empty.mp ht,image_empty,card_empty,Nat.cast_zero]
  exact (exp_pos _).le

#print axioms projectedCount
end Gap287.G41.HB.Shifts
end
