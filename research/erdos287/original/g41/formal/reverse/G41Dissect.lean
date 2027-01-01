import G41ProfileRate

/-! Integrate functions of all logarithmic exponents, with the last
coordinate fixed by the specified total. A finite weighted union of bin
boxes can be disassembled into independently integrated rates. -/
open MeasureTheory
open scoped ENNReal
namespace Gap287.G41.Reverse
set_option maxHeartbeats 6000000

noncomputable def alphaSlice : ℕ → ℝ → (List ℝ → ℝ≥0∞) → ℝ≥0∞
  | 0, t, F => F [t]
  | n+1, t, F => ∫⁻ v, alphaSlice n (t-v) (fun u => F (v::u))

noncomputable def tile : List ℕ → List ℝ → ℝ≥0∞
  | [], [] => 1
  | a::x, v::u => factor a v * tile x u
  | _, _ => 0

theorem alphaCongr (n : ℕ) (t : ℝ) (F G : List ℝ → ℝ≥0∞)
    (h : ∀ u, u.length = n+1 → u.sum = t → F u = G u) :
    alphaSlice n t F = alphaSlice n t G := by
  induction n generalizing t F G with
  | zero => exact h [t] rfl (by simp)
  | succ n ih =>
    rw [alphaSlice,alphaSlice]
    apply lintegral_congr_ae
    apply ae_of_all
    intro v
    exact ih (t-v) (fun u => F (v::u)) (fun u => G (v::u))
      fun u l s => h (v::u) (by rw [List.length_cons,l]) (by rw [List.sum_cons,s]; ring)

private lemma peel {x : List ℕ} {n : ℕ} (h : x.length = n+2) (v : ℝ) (u : List ℝ) :
    tile x (v::u) = factor (x.headD 0) v * tile x.tail u := by
  cases x with
  | nil => simp at h
  | cons => rfl

private lemma peelRate {x : List ℕ} {n : ℕ} (h : x.length = n+2) (t : ℝ) :
    rate x t = ∫⁻ v, factor (x.headD 0) v * rate x.tail (t-v) := by
  cases x with
  | nil => simp at h
  | cons a x =>
    cases x with
    | nil => simp at h
    | cons => rw [rate]; rfl

private lemma measurableFactor (a : ℕ) : Measurable (factor a) := by
  unfold factor exponentBin
  apply Measurable.indicator _ measurableSet_Ico
  fun_prop

private lemma measurableProduct (a : ℕ) (x : List ℕ) (t : ℝ) :
    Measurable (fun v => factor a v * rate x (t-v)) :=
  (measurableFactor a).mul ((rateMeasurable x).comp (measurable_const.sub measurable_id))

theorem finiteBoxes {ι : Type} (n : ℕ) (t : ℝ) (I : Finset ι)
    (x : ι → List ℕ) (w : ι → ℝ≥0∞) (l : ∀ i ∈ I, (x i).length = n+1) :
    alphaSlice n t (fun u => ∑ i ∈ I, w i * tile (x i) u) =
    ∑ i ∈ I, w i * rate (x i) t := by
  induction n generalizing t x w with
  | zero =>
    rw [alphaSlice]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨a,e⟩ := List.length_eq_one_iff.mp (l i hi)
    rw [e,rate,tile,tile,mul_one]
  | succ n ih =>
    let y := fun i => (x i).tail
    let a := fun i => (x i).headD 0
    have ly : ∀ i ∈ I, (y i).length = n+1 := by
      intro i hi
      rw [show y i = (x i).tail by rfl,List.length_tail,l i hi]
      omega
    rw [alphaSlice]
    calc
      _ = ∫⁻ v, ∑ i ∈ I, w i * (factor (a i) v * rate (y i) (t-v)) := by
        apply lintegral_congr_ae
        apply ae_of_all
        intro v
        dsimp only
        let b := fun i => w i * factor (a i) v
        calc
          _ = alphaSlice n (t-v) (fun u => ∑ i ∈ I, b i * tile (y i) u) := by
            apply alphaCongr
            intro u _ _
            apply Finset.sum_congr rfl
            intro i hi
            rw [peel (l i hi),← mul_assoc]
          _ = _ := by
            rw [ih (t-v) y b ly]
            apply Finset.sum_congr rfl
            intro i _
            exact mul_assoc _ _ _
      _ = _ := by
        rw [lintegral_finsetSum I (f := fun i v => w i * (factor (a i) v * rate (y i) (t-v)))
          (fun i _ => measurable_const.mul (measurableProduct (a i) (y i) t))]
        apply Finset.sum_congr rfl
        intro i hi
        rw [peelRate (l i hi),lintegral_const_mul _ (measurableProduct (a i) (y i) t)]

#print axioms alphaCongr
#print axioms finiteBoxes
end Gap287.G41.Reverse
