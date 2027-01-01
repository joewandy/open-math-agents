import G41RosserLevel
import G41PartialSum

/-! Exact cumulative mass of the child parameters and the resulting L6
comparison for every continuous decreasing nonnegative test. -/
noncomputable section
namespace Gap287.G41.Rosser
open Finset Real Price MeasureTheory
set_option maxHeartbeats 2000000

def K : ℝ := 1+1/10^15

structure Density (P : Finset ℕ) (g : ℕ → ℝ) (z : ℝ) : Prop where
  pr : Primes P
  range : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1
  ratio : ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ z →
    miss P g x ≤ K*(y/x)*miss P g y

variable {P : Finset ℕ} {g : ℕ → ℝ} {D r z x y s t : ℝ} {up : Bool}

theorem Density.units (h : Density P g z) : UnitWeights P g :=
  fun p hp => ⟨(h.range p hp).1,(h.range p hp).2.le⟩

theorem Density.pos (h : Density P g z) (x : ℝ) : 0 < miss P g x :=
  prod_pos fun _ hp => sub_pos.mpr (h.range _ (mem_filter.mp hp).1).2

theorem Density.narrow (h : Density P g z) (le : y ≤ z) : Density P g y :=
  ⟨h.pr,h.range,fun a b ap ab by' => h.ratio a b ap ab (by'.trans le)⟩

theorem variation (pr : Primes P) (g : ℕ → ℝ) (z : ℝ) :
    (∑ p ∈ through P z, g p * miss P g (lg p)) = 1 - miss P g z := by
  apply Eq.trans _ (telescope (through P z) g)
  apply sum_congr rfl
  intro p hp
  rw [exactBelow pr hp]
  rfl

theorem segment (pr : Primes P) (g : ℕ → ℝ) (le : x ≤ y) :
    (∑ p ∈ through P y with x ≤ lg p, g p * miss P g (lg p)) = miss P g x - miss P g y := by
  have eq : ((through P y).filter fun p => x ≤ lg p) = through P y \ through P x := by
    ext p
    simp only [through,mem_filter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,fun bad => h.2.not_gt bad.2⟩,
      fun h => ⟨h.1,le_of_not_gt fun a => h.2 ⟨h.1.1,a⟩⟩⟩
  rw [eq,sum_sdiff_eq_sub (throughSubset P le),variation pr,variation pr]
  ring

theorem cumulative (pr : Primes P) (g : ℕ → ℝ) (rp : 0 < r) (dp : 0 < D)
    (lo : r-1 ≤ t) :
    (∑ p ∈ through P (D/r) with param D p ≤ t, g p * miss P g (lg p)) =
      miss P g (D/(t+1)) - miss P g (D/r) := by
  have le : r ≤ t+1 := by linarith only [lo]
  have tp := rp.trans_le le
  have mid (p : ℕ) (hp : p ∈ through P (D/r)) : param D p ≤ t ↔ D/(t+1) ≤ lg p := by
    rw [param,sub_le_iff_le_add,div_le_iff₀ (lgPositive (pr _ (mem_filter.mp hp).1)),
      div_le_iff₀ tp,mul_comm]
  rw [filter_congr mid]
  exact segment pr g (div_le_div_of_nonneg_left dp.le rp le)

theorem Density.cap (h : Density P g z) (rp : 0 < r) (dp : 0 < D) (top : D/r ≤ z) :
    Caps (through P (D/r)) (param D) (fun p => g p * miss P g (lg p)) (r-1)
      ((K-1)*miss P g (D/r)) ((K/r)*miss P g (D/r)) := by
  intro t lo
  have le : r ≤ t+1 := by linarith only [lo]
  have tp := rp.trans_le le
  rw [cumulative h.pr g rp dp lo]
  apply (sub_le_sub (h.ratio (D/(t+1)) (D/r) (div_pos dp tp)
    (div_le_div_of_nonneg_left dp.le rp le) top) (le_refl (miss P g (D/r)))).trans
  apply le_of_eq
  field_simp
  ring

theorem L6 (h : Density P g z) (zp : 0 < z) (level : D = s*z)
    (dom : cutoff up ≤ s) {q : ℝ → ℝ} (cont : Continuous q)
    (anti : AntitoneOn q (Set.Ici (radius up s-1)))
    (nonneg : ∀ u, radius up s-1 ≤ u → 0 ≤ q u) :
    ∃ T : ℝ, radius up s-1 ≤ T ∧
      (∑ p ∈ through P (D/radius up s), g p * miss P g (lg p) * q (param D p)) ≤
      miss P g (D/radius up s) * ((K-1)*q (radius up s-1) +
        (K/radius up s)*(∫ x in radius up s-1..T, q x)) := by
  obtain ⟨dp,_,top⟩ := newBounds zp level dom
  have rp := radiusPos dom
  have cap := h.cap rp dp top
  have mp := h.pos (D/radius up s)
  obtain ⟨T,tle,cost⟩ := partialBound
    (mul_nonneg (show 0 ≤ K-1 by norm_num [K]) mp.le)
    (mul_nonneg (div_nonneg (show 0 ≤ K by norm_num [K]) rp.le) mp.le)
    cont anti nonneg
    (fun p hp => mul_nonneg (h.range p (mem_filter.mp hp).1).1 (h.pos _).le)
    (fun p hp => (child h.pr dom hp).2.1) cap
  refine ⟨T,tle,cost.trans ?_⟩
  exact le_of_eq (by ring)

#print axioms Density.units
#print axioms Density.pos
#print axioms Density.narrow
#print axioms variation
#print axioms segment
#print axioms cumulative
#print axioms Density.cap
#print axioms L6
end Gap287.G41.Rosser
