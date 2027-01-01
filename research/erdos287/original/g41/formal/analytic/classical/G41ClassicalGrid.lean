import G41ClassicalSlice

/-! Exact finite representation of the physical kernel. The first lemma
is from Galuisss/erdos-287-lean at 5c8d4de, ModerateTypeI/FirstMellin/
SecondPoisson/Cutoff.lean lines 11–38, in this local namespace. -/
noncomputable section
namespace Gap287.G41.Smooth
open Finset Erdos287 Erdos287.PairPrimeMoment Gap287.Signed
open scoped Classical SchwartzMap FourierTransform
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
attribute [local irreducible] DICutoff.order

theorem typeISecondNativeKernel_cutoff_finite_nat {D : ℝ} (hD : 0 < D)
    (c v : ℕ+) (u : ℕ) (w : ℤ) :
    (∑' n : ℤ, typeISecondNativeKernel c v u w n *
      DICutoff.schwartzPhi DICutoff.order ((n : ℝ) / D)) =
      ∑ n ∈ Icc 0 ⌈5 * D⌉₊, typeIFirstNativeKernel c (u * n) v w *
        DICutoff.schwartzPhi DICutoff.order ((n : ℝ) / D) := by
  classical
  rw [sum_nat_Icc_eq_int_Icc]
  rw [tsum_eq_sum (s := Icc (0 : ℤ) (⌈5 * D⌉₊ : ℤ))]
  · apply sum_congr rfl
    intro n hn
    have hn0 := (mem_Icc.mp hn).1
    have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0
    have hreal : (n.toNat : ℝ) = n := by exact_mod_cast hcast
    rw [← hcast, typeISecondNativeKernel_nat]
    simp only [Int.cast_natCast, Int.toNat_natCast]
  · intro n hn
    have hn' : ¬(0 ≤ n ∧ n ≤ (⌈5 * D⌉₊ : ℤ)) := fun h ↦ hn (mem_Icc.mpr h)
    rcases not_and_or.mp hn' with hlo | hhi
    · have hn0 : (n : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hlo
      have hr : (n : ℝ) / D ≤ 1 / 2 := (div_le_iff₀ hD).mpr (by linarith)
      simp only [DICutoff.schwartzPhi_apply, DICutoff.phi_eq_zero_left hr,
        Complex.ofReal_zero, mul_zero]
    · have hceil : 5 * D ≤ (⌈5 * D⌉₊ : ℝ) := Nat.le_ceil _
      have hnhi : (⌈5 * D⌉₊ : ℝ) < n := by exact_mod_cast lt_of_not_ge hhi
      have hr : 5 ≤ (n : ℝ) / D := (le_div_iff₀ hD).mpr (by linarith)
      simp only [DICutoff.schwartzPhi_apply, DICutoff.phi_eq_zero_right hr,
        Complex.ofReal_zero, mul_zero]

abbrev Cell := ℕ+ × ℕ

def cells (D C : ℝ) : Finset Cell :=
  typeISecondCompactPNats C ×ˢ Icc 0 ⌈5 * D⌉₊

def weight (D C : ℝ) (p : Cell) : ℝ :=
  DICutoff.phi DICutoff.order ((p.1 : ℝ) / C) *
    DICutoff.phi DICutoff.order ((p.2 : ℝ) / D)

def kernel (D C : ℝ) (u : ℕ+) (k : Key) : ℂ :=
  ∑ p ∈ cells D C, (weight D C p : ℂ) *
    typeIFirstNativeKernel p.1 (u * p.2) k.1 k.2

variable {R H : Finset ℕ} {A : ℤ} {r h : ℕ} {K M ε X U D C F : ℝ} {J : Type}
  {s : Slice} {u : ℕ+} {P : Finset Key}

theorem weight_bounds (D C : ℝ) (p : Cell) : 0 ≤ weight D C p ∧ weight D C p ≤ 1 := by
  obtain ⟨l,v⟩ := DICutoff.phi_bounds DICutoff.order ((p.1 : ℝ) / C)
  obtain ⟨l',v'⟩ := DICutoff.phi_bounds DICutoff.order ((p.2 : ℝ) / D)
  exact ⟨mul_nonneg l l', (mul_le_of_le_one_right l v').trans v⟩

theorem cells_card (hD : 1 ≤ D) (hC : 1 ≤ C) :
    ((cells D C).card : ℝ) ≤ 42 * C * D := by
  have cc : (typeISecondCompactPNats C).card ≤ (Icc 1 ⌈5 * C⌉₊).card := by
    apply card_le_card_of_injOn (fun n : ℕ+ => (n:ℕ))
    · intro n hn
      exact mem_subtype.mp hn
    exact fun _ _ _ _ e => Subtype.ext e
  have c : ((typeISecondCompactPNats C).card : ℝ) ≤ 6 * C := by
    rw [Nat.card_Icc,Nat.add_sub_cancel] at cc
    have z : (⌈5*C⌉₊ : ℝ) < 5*C + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith only [z,hC,Nat.cast_le (α := ℝ).mpr cc]
  have d : ((Icc 0 ⌈5 * D⌉₊).card : ℝ) ≤ 7 * D := by
    rw [Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one]
    have z : (⌈5*D⌉₊ : ℝ) < 5*D + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  rw [cells, card_product, Nat.cast_mul]
  exact (mul_le_mul c d (Nat.cast_nonneg _) (by linarith)).trans_eq (by ring)

theorem norm_kernel (hD : 1 ≤ D) (hC : 1 ≤ C) (u : ℕ+) (k : Key) :
    ‖kernel D C u k‖ ≤ 42 * C * D := by
  apply (norm_sum_le _ _).trans
  refine le_trans (b := ∑ _p ∈ cells D C, (1:ℝ)) (sum_le_sum ?_) ?_
  · intro p _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_bounds D C p).1]
    apply (mul_le_of_le_one_left (norm_nonneg _) (weight_bounds D C p).2).trans
    unfold typeIFirstNativeKernel
    split_ifs with hq
    · unfold Kloosterman.reciprocalPhase
      split_ifs <;> simp only [Kloosterman.stdAddChar_norm, norm_zero, le_refl, zero_le_one]
    simp
  simpa using cells_card hD hC

theorem kernel_eq (hD : 0 < D) (C : ℝ) (u v : ℕ+) (w : ℤ) :
    (∑ c ∈ typeISecondCompactPNats C, DICutoff.schwartzPhi DICutoff.order ((c:ℝ) / C) *
      ∑' n : ℤ, typeISecondNativeKernel c v u w n *
        DICutoff.schwartzPhi DICutoff.order ((n:ℝ) / D)) =
    kernel D C u (v,w) := by
  simp only [kernel, cells, sum_product, typeISecondNativeKernel_cutoff_finite_nat hD, mul_sum]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro n _
  simp only [weight,DICutoff.schwartzPhi_apply,Complex.ofReal_mul]
  ring

theorem physical_line (hD : 0 < D) (hu : u ∈ posWin U) (hP : P ⊆ s.keys) (z : Key → ℂ) :
    physical D C s.T U s.V s.neg (line u P z) =
      ∑ k ∈ P, z k * kernel D C u k := by
  rw [original_eq, ← select_sum (fun k => z k * kernel D C u k) hu hP]
  unfold sharedShortPhysicalBlock
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  rw [kernel_eq hD]
  unfold line
  split
  · rename_i e
    rw [show i = u from Subtype.ext e.1]
    simp [e.2]
  rename_i n
  simp only [ite_eq_right n,zero_mul]

theorem slice_bound (b : Box R H A r h K) (label : Row → J) (a : Row → ℂ)
    (ha : ∀ t ∈ R ×ˢ H, ‖a t‖ ≤ M)
    (hu : u ∈ posWin U) (hP : P ⊆ s.keys) (ok : s.Valid ε X U D C F) :
    ‖∑ k ∈ P, merged (rect R H) A label a k * kernel D C u k‖ ≤
      s.cost ε X U D C F (energyCap K M r h) := by
  rw [← physical_line (zero_lt_one.trans_le ok.1.d) hu hP]
  exact line_bound b label a ha hu hP ok

#print axioms cells_card
#print axioms norm_kernel
#print axioms physical_line
#print axioms slice_bound
end Gap287.G41.Smooth
end
