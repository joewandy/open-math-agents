import G41Volume
import G41Symmetry

/-! Nonnegative iterated integrals in the first n coordinates of a
unit-cube slice. The final coordinate is determined by the total.
Using extended real values retains any infinite integrals. -/
open MeasureTheory
open scoped ENNReal
namespace Gap287.G41.Reverse
set_option maxHeartbeats 4000000

noncomputable def fiber : ℕ → ℝ → (List ℝ → ℝ≥0∞) → ℝ≥0∞
  | 0, s, F => if 0 ≤ s ∧ s < 1 then F [s] else 0
  | n+1, s, F =>
    ∫⁻ t in Set.Ico (0:ℝ) 1, fiber n (s-t) (fun u => F (t::u))

theorem fiberMono (n : ℕ) (s : ℝ) (F G : List ℝ → ℝ≥0∞)
    (h : ∀ u, cube u → u.length = n+1 → u.sum = s → F u ≤ G u) :
    fiber n s F ≤ fiber n s G := by
  induction n generalizing s F G with
  | zero =>
    rw [fiber,fiber]
    split
    · rename_i e
      exact h [s] (by simpa [cube] using (show 0 ≤ s ∧ s ≤ 1 from ⟨e.1,e.2.le⟩)) rfl (by simp)
    · exact le_rfl
  | succ n ih =>
    rw [fiber,fiber]
    refine setLIntegral_mono' measurableSet_Ico fun t ht => ih _ _ _ ?_
    intro u c l a
    exact h (t::u) (cubeCons.mpr ⟨⟨ht.1,ht.2.le⟩,c⟩)
      (by rw [List.length_cons,l]) (by rw [List.sum_cons,a]; ring)

theorem fiberScale (n : ℕ) (s : ℝ) (a : ℝ≥0∞) (ha : a ≠ ⊤) (F : List ℝ → ℝ≥0∞) :
    fiber n s (fun u => a * F u) = a * fiber n s F := by
  induction n generalizing s F with
  | zero => rw [fiber,fiber]; split <;> simp
  | succ n ih =>
    rw [fiber,fiber,← lintegral_const_mul' _ _ ha]
    exact setLIntegral_congr_fun measurableSet_Ico fun t _ => ih (s-t) (fun u => F (t::u))

theorem fiberAdd (n : ℕ) (s : ℝ) (F G : List ℝ → ℝ≥0∞) :
    fiber n s F + fiber n s G ≤ fiber n s (fun u => F u + G u) := by
  induction n generalizing s F G with
  | zero => rw [fiber,fiber,fiber]; split <;> simp
  | succ n ih =>
    rw [fiber,fiber,fiber]
    exact (le_lintegral_add _ _).trans (lintegral_mono fun t =>
      ih (s-t) (fun u => F (t::u)) (fun u => G (t::u)))

theorem fiberSum {α : Type} (n : ℕ) (s : ℝ) (zs : List α) (F : α → List ℝ → ℝ≥0∞)
    (a : ℝ≥0∞) (h : ∀ z ∈ zs, a ≤ fiber n s (F z)) :
    zs.length * a ≤ fiber n s (fun u => (zs.map fun z => F z u).sum) := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.length_cons,Nat.cast_succ,add_mul,one_mul,List.map_cons,List.sum_cons]
    rw [add_comm]
    exact (add_le_add (h _ (.head _)) (ih fun y hy => h _ (.tail _ hy))).trans (fiberAdd _ _ _ _)

theorem fiberVolume (n : ℕ) (s : ℝ) :
    fiber n s (fun _ => 1) = ENNReal.ofReal (slice n s) := by
  induction n generalizing s with
  | zero => rw [fiber,slice]; split <;> simp
  | succ n ih =>
    rw [fiber,← slicePanel,intervalIntegral.integral_of_le zero_le_one,
      ofReal_integral_eq_lintegral_ofReal (sliceIntegrable n s).1
        (ae_of_all _ (fun u => sliceNonneg n (s-u))),
      Measure.restrict_congr_set (α := ℝ) (μ := volume) Ico_ae_eq_Ioc]
    exact lintegral_congr_ae (ae_of_all _ fun t => ih (s-t))

theorem fiberLimit (n : ℕ) (s : ℝ) (K : ℝ) (F : List ℝ → ℝ≥0∞)
    (h : ∀ u, cube u → u.length = n+1 → u.sum = s → F u ≤ ENNReal.ofReal K) :
    fiber n s F ≤ ENNReal.ofReal K * ENNReal.ofReal (slice n s) := by
  rw [← fiberVolume,← fiberScale _ _ _ ENNReal.ofReal_ne_top]
  exact fiberMono n s _ _ fun u c l e => by simpa using h u c l e

#print axioms fiberMono
#print axioms fiberScale
#print axioms fiberAdd
#print axioms fiberSum
#print axioms fiberVolume
#print axioms fiberLimit
end Gap287.G41.Reverse
