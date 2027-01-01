import G41ClassicalFibre
import Complete

/-! The actual G39 physical estimate on a single nonzero signed
determinant window, with support restricted to one positive first index. -/

noncomputable section
namespace Gap287.G41.Smooth
open Finset Erdos287 Erdos287.PairPrimeMoment Gap287.Signed
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
attribute [local irreducible] DICutoff.order

structure Slice where
  V : ℝ
  T : ℝ
  neg : Bool

def Slice.keys (s : Slice) : Finset Key := win s.V ×ˢ (win s.T).image (signed s.neg)

def Slice.Valid (s : Slice) (ε X U D C F : ℝ) : Prop :=
  Ranges ε X U s.V D C s.T ∧ Divisors U s.V F ∧
  AllWindows ε X U s.V D C s.T (U * s.V) ∧ s.T ≤ U * s.V

def Slice.cost (s : Slice) (ε X U D C F E : ℝ) : ℝ :=
  price ε X U s.V D C s.T E (ordinary U s.V D C s.T F E)

variable {R H : Finset ℕ} {A : ℤ} {r h : ℕ} {K M ε X U D C F : ℝ} {J : Type}
  {s : Slice} {u : ℕ+} {P : Finset Key}

theorem select_sum {Z : Type} [AddCommMonoid Z] (f : Key → Z)
    (hu : u ∈ posWin U) (hP : P ⊆ s.keys) :
    (∑ i ∈ posWin U, ∑ v ∈ posWin s.V, ∑ w ∈ (win s.T).image (signed s.neg),
      if (i:ℕ) = u ∧ ((v:ℕ),w) ∈ P then f (v,w) else 0) = ∑ k ∈ P, f k := by
  rw [sum_eq_single_of_mem u hu]
  · simp only [true_and]
    have hv : ∀ v ∈ win s.V, 0 < v :=
      fun _ h => (mem_Icc.mp (mem_filter.mp h).1).1
    rw [show (∑ v ∈ posWin s.V, ∑ w ∈ (win s.T).image (signed s.neg),
        if ((v:ℕ),w) ∈ P then f (v,w) else 0) =
      ∑ v ∈ win s.V, ∑ w ∈ (win s.T).image (signed s.neg),
        if (v,w) ∈ P then f (v,w) else 0 from sum_subtype_of_mem
        (fun v : ℕ => ∑ w ∈ (win s.T).image (signed s.neg),
          if (v,w) ∈ P then f (v,w) else 0) hv]
    have eq : s.keys.filter (· ∈ P) = P := by
      ext k
      exact mem_filter.trans ⟨And.right, fun h => ⟨hP h,h⟩⟩
    simpa only [Slice.keys,sum_product] using
      (show (∑ k ∈ s.keys, if k ∈ P then f k else 0) = ∑ k ∈ P, f k by
        rw [← sum_filter,eq])
  · intro i _ h
    have n : (i : ℕ) ≠ u := fun e => h (Subtype.ext e)
    simp [n]

def line (u : ℕ+) (P : Finset Key) (z : Key → ℂ) : Table :=
  fun i v w => if i = (u:ℕ) ∧ (v,w) ∈ P then z (v,w) else 0

theorem line_energy (hu : u ∈ posWin U) (hP : P ⊆ s.keys) (z : Key → ℂ) :
    energy s.T U s.V s.neg (line u P z) = ∑ k ∈ P, ‖z k‖ ^ 2 := by
  rw [← select_sum (fun k => ‖z k‖ ^ 2) hu hP]
  unfold energy
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  unfold line
  split <;> simp

theorem cost_mono (ok : s.Valid ε X U D C F) {E E' : ℝ} (h : E ≤ E') :
    s.cost ε X U D C F E ≤ s.cost ε X U D C F E' := by
  obtain ⟨t,hF,_,_⟩ := ok
  have hu := zero_lt_one.trans t.u
  have ht := zero_lt_one.trans_le t.t
  have hx := zero_lt_one.trans_le t.cap
  have hc := zero_lt_one.trans_le t.c
  have hd := zero_lt_one.trans_le t.d
  have hv := zero_lt_one.trans_le t.v
  have hf := zero_lt_one.trans_le hF.1
  have l := Real.log_nonneg (show 1 ≤ 2 * s.T by linarith [t.t])
  have m := Real.log_nonneg (show 1 ≤ 4 * s.V by linarith [t.v])
  unfold Slice.cost price endTerms
  apply add_le_add
  · exact add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (by positivity)))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by positivity))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro j _
  unfold ordinary
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (by positivity))

/-- No eigenvalue, coefficient-energy or signed-sum hypothesis. -/
theorem line_bound (b : Box R H A r h K) (label : Row → J) (a : Row → ℂ)
    (ha : ∀ t ∈ R ×ˢ H, ‖a t‖ ≤ M)
    (hu : u ∈ posWin U) (hP : P ⊆ s.keys) (ok : s.Valid ε X U D C F) :
    ‖physical D C s.T U s.V s.neg (line u P (merged (rect R H) A label a))‖ ≤
      s.cost ε X U D C F (energyCap K M r h) := by
  apply (complete_classical ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 s.neg _).trans
  apply cost_mono ok
  rw [line_energy hu hP]
  exact merged_energy b label a ha P

#print axioms select_sum
#print axioms line_energy
#print axioms cost_mono
#print axioms line_bound
end Gap287.G41.Smooth
end
