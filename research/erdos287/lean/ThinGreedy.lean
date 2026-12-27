import CenterMass

/-!
First remove whole sites with total reciprocal mass at most a prescribed
target. A set maximal in cardinality falls short by at most one site's
mass. The remaining adjustment falls in the central Fourier window.
-/

noncomputable section
namespace Gap287.G23.Thinning

open Finset Real
open scoped Classical


open Gap287.G23.Center

variable {D S U A : Finset ℕ} {y δ : ℚ} {N Q : ℕ}

theorem greedy (lo : 0 ≤ y) (hi : y ≤ mass D) (dp : 0 ≤ δ)
    (step : ∀ n ∈ D, (n:ℚ)⁻¹ ≤ δ) :
    ∃ U ⊆ D, mass U ≤ y ∧ y ≤ mass U + δ := by
  let L := D.powerset.filter (fun V => mass V ≤ y)
  have start : (∅ : Finset ℕ) ∈ L :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [mass] using lo⟩
  obtain ⟨U,hu,maximal⟩ := exists_max_image L card ⟨_,start⟩
  obtain ⟨inside,bound⟩ := mem_filter.mp hu
  have sub := mem_powerset.mp inside
  refine ⟨U,sub,bound,?_⟩
  by_cases all : D ⊆ U
  · exact hi.trans ((mass_mono all).trans (le_add_of_nonneg_right dp))
  obtain ⟨i,hd,no⟩ := exists_of_ssubset (show U ⊂ D from ⟨sub,all⟩)
  have high : y < mass (insert i U) := by
    by_contra! h
    have inL : insert i U ∈ L :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hd sub),h⟩
    have size := maximal _ inL
    rw [card_insert_of_notMem no] at size
    omega
  have formula : mass (insert i U) = (i:ℚ)⁻¹ + mass U := sum_insert no
  linarith only [high,formula,step i hd]

theorem remaining_grid (grid : ∃ z : ℤ, (Q:ℚ)*mass S = z) (dvd : ∀ n ∈ U, n ∣ Q) :
    ∃ z : ℤ, (Q:ℚ)*(mass S - 1 - mass U) = z := by
  obtain ⟨k,hk⟩ := grid
  refine ⟨k - (Q:ℤ) - ∑ n ∈ U, ((Q/n:ℕ):ℤ),?_⟩
  rw [mul_sub,mul_sub,mul_one,hk,mass_scaled dvd,Int.cast_sub,Int.cast_sub,Int.cast_natCast]

theorem central_remainder (wide : 8/(N:ℚ) ≤ mass A)
    (low : mass U ≤ mass S - 1 - mass A/2)
    (high : mass S - 1 - mass A/2 ≤ mass U + 4/(N:ℚ)) :
    let x := mass S - 1 - mass U
    0 ≤ x ∧ x ≤ mass A ∧ |(mass A:ℝ)/2 - (x:ℝ)| ≤ 4/(N:ℝ) := by
  dsimp
  rw [show 8/(N:ℚ) = 2*(4/(N:ℚ)) by ring] at wide
  have pos := mass_nonneg A
  have nz : (0:ℚ) ≤ 4/N := by positivity
  refine ⟨by linarith only [low,pos],by linarith only [high,wide],?_⟩
  have b : |mass A/2 - (mass S - 1 - mass U)| ≤ 4/(N:ℚ) := by
    rw [abs_le]
    constructor <;> linarith only [low,high,nz]
  have t := (Rat.cast_le (K := ℝ)).mpr b
  push_cast at t ⊢
  exact t

theorem corrections [NeZero Q] (big : 100 ≤ N)
    (data : ∀ n ∈ A, n ∣ Q ∧ N ≤ 4*n ∧ n ≤ N)
    (small : mass A < 1) (wide : 8/(N:ℚ) ≤ mass A)
    (grid : ∃ z : ℤ, (Q:ℚ)*mass S = z)
    (dvd : ∀ n ∈ D, n ∣ Q) (step : ∀ n ∈ D, (n:ℚ)⁻¹ ≤ 4/(N:ℚ))
    (lo : 0 ≤ mass S - 1 - mass A/2) (hi : mass S - 1 - mass A/2 ≤ mass D) :
    ∃ U ⊆ D, (1 - tail Q N A) / Q ≤
      (#(representations A (mass S - 1 - mass U)):ℝ) / 2^#A := by
  obtain ⟨U,sub,l,h⟩ := greedy lo hi (by positivity) step
  obtain ⟨a,b,c⟩ := central_remainder wide l h
  exact ⟨U,sub,probability (by omega) (fun n g => (data n g).1)
    (fun n g => (data n g).2.1) small
    (remaining_grid grid (fun n g => dvd n (sub g))) a b c⟩

#print axioms greedy
#print axioms remaining_grid
#print axioms central_remainder
#print axioms corrections
end Gap287.G23.Thinning
end
