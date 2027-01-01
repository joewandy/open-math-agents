import G41PrimeReciprocal

/-! Replace one labelled prime at a time. The tail is first discrete,
and is replaced inductively inside the integral of the first coordinate. -/
noncomputable section
namespace Gap287.G41.Substitution
open Finset Real Reverse MeasureTheory
open scoped ENNReal Classical
set_option maxHeartbeats 4000000

variable {V ε l r : ℝ} {a : ℕ} {x : List ℕ}

private lemma integrate (hv : 1 ≤ V) (ha : 4 ≤ a) (b : ℕ) (y : List ℕ)
    (lp : 0 < l) (lr : l < r) {c : ℝ} (cp : 0 ≤ c)
    (ih : ∀ u v : ℝ, 0 < u → u < v →
      ((hits V (b::y) u v).card : ℝ≥0∞) ≤ productMass V (b::y) u v + ENNReal.ofReal (c*v)) :
    (∫⁻ p in physicalBin V a, ENNReal.ofReal (1/log p) *
      ((hits V (b::y) (l/p) (r/p)).card : ℝ≥0∞)) ≤
        productMass V (a::b::y) l r + ENNReal.ofReal (c*r*(2*V)) := by
  have m : Measurable (fun p : ℝ => ENNReal.ofReal (1/log p) * ENNReal.ofReal (c*(r/p))) :=
    by fun_prop
  rw [productMass]
  apply le_trans _ (add_le_add le_rfl (nextCost hv ha cp (lp.trans lr).le))
  rw [← lintegral_add_right _ m]
  apply setLIntegral_mono' (measurableBin (zero_lt_one.trans_le hv) a)
  intro p hp
  have pp := positiveBin hp
  rw [← mul_add]
  exact mul_le_mul_right (ih _ _ (div_pos lp pp) (div_lt_div_of_pos_right lr pp)) _

private lemma inductionBound (hv : 1 ≤ V) (ep : 0 ≤ ε) (one : OnePrime V ε)
    (nx : x ≠ []) (good : ∀ a ∈ x, 4 ≤ a ∧ a ≤ 64) (lp : 0 < l) (lr : l < r) :
    ((hits V x l r).card : ℝ≥0∞) ≤ productMass V x l r +
      ENNReal.ofReal ((x.length:ℝ)*ε*(2*V)^(x.length-1)*r) := by
  have vp := zero_lt_one.trans_le hv
  induction x generalizing l r with
  | nil => exact (nx rfl).elim
  | cons a x ih =>
    obtain ⟨ha,ua⟩ := good a (.head _)
    have tail : ∀ b ∈ x, 4 ≤ b ∧ b ≤ 64 := fun b hb => good b (.tail _ hb)
    rw [splitHead vp]
    cases x with
    | nil =>
      simpa [lists] using one a ha ua l r lp lr
    | cons b y =>
      have rp := lp.trans lr
      let c := ((b::y).length:ℝ)*ε*(2*V)^((b::y).length-1)
      have ci : 0 ≤ c := by unfold c; positivity
      have below (u v : ℝ) (up : 0 < u) (uv : u < v) :
          ((hits V (b::y) u v).card : ℝ≥0∞) ≤
            productMass V (b::y) u v + ENNReal.ofReal (c*v) :=
        ih (by simp) tail up uv
      have first (z : List ℕ) (hz : z ∈ lists V (b::y)) :
          (((bin V a).filter fun p : ℕ => (p:ℝ) ∈ Set.Ioc (l/z.prod) (r/z.prod)).card : ℝ≥0∞) ≤
            productMass V [a] (l/z.prod) (r/z.prod) + ENNReal.ofReal (ε*(r/z.prod)) := by
        have z0 : 0 < (z.prod:ℝ) := by exact_mod_cast prodPositive vp hz
        exact one a ha ua _ _ (div_pos lp z0) (div_lt_div_of_pos_right lr z0)
      apply le_trans (sum_le_sum first)
      rw [sum_add_distrib,swapHead vp]
      apply le_trans (add_le_add (integrate hv ha b y lp lr ci below)
        (firstCost hv ep rp.le (fun i hi => (tail i hi).2)))
      rw [add_assoc,← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply le_of_eq
      congr 2
      unfold c
      simp only [List.length_cons,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
      ring

/-- Any nonempty list in the required bins, with no multiplicity restriction. -/
theorem bound (hv : 1 ≤ V) (ep : 0 ≤ ε) (one : OnePrime V ε)
    (nx : x ≠ []) (good : ∀ a ∈ x, 4 ≤ a ∧ a ≤ 64) (lp : 0 < l) (lr : l < r) :
    ((hits V x l r).card : ℝ≥0∞) ≤ productMass V x l r +
      ENNReal.ofReal ((x.length:ℝ)*ε*r*(2*V)^(x.length-1)) := by
  rw [mul_right_comm ((x.length:ℝ)*ε) r]
  exact inductionBound hv ep one nx good lp lr

private lemma size (h : ∀ a ∈ x, 4 ≤ a) :
    4*x.length ≤ x.sum ∧ ∀ a ∈ x, a + 4*(x.length-1) ≤ x.sum := by
  induction x with
  | nil => simp
  | cons b y ih =>
    obtain ⟨lo,hi⟩ := ih fun i e => h i (.tail _ e)
    have b4 := h b (.head _)
    rw [List.length_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | e
    · omega
    have := hi a e
    omega

theorem profileSize (hx : x ∈ profiles) :
    x ≠ [] ∧ x.length ≤ 17 ∧ ∀ a ∈ x, 4 ≤ a ∧ a ≤ 64 := by
  obtain ⟨_,h,lo,hi,_⟩ := fullRange.mp hx
  obtain ⟨len,ap⟩ := size h
  refine ⟨by rintro rfl; simp at lo,by omega,?_⟩
  intro a ha
  exact ⟨h a ha,by have := ap a ha; omega⟩

/-- Uniform version for the finite catalogue, including the lower faces. -/
theorem profile (hv : 1 ≤ V) (ep : 0 ≤ ε) (one : OnePrime V ε)
    (hx : x ∈ profiles) (lp : 0 < l) (lr : l < r) :
    ((hits V x l r).card : ℝ≥0∞) ≤ productMass V x l r +
      ENNReal.ofReal (17*ε*r*(2*V)^16) := by
  obtain ⟨nx,h,good⟩ := profileSize hx
  apply le_trans (bound hv ep one nx good lp lr)
  refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
  have rp := lp.trans lr
  have u : 1 ≤ 2*V := by linarith only [hv]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (x.length:ℝ) ≤ 17 by exact_mod_cast h) ep) rp.le)
    (pow_le_pow_right₀ u (by omega)) (pow_nonneg (zero_le_one.trans u) _) (by positivity)

#print axioms bound
#print axioms profileSize
#print axioms profile
end Gap287.G41.Substitution
