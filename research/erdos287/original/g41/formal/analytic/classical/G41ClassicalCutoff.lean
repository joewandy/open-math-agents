import G41ClassicalRecovery

/-! Restore the sharp interval against the original centred kernel.
Only actual products in the open support need be controlled. -/
noncomputable section
namespace Gap287.G41.Smooth
open Real Finset Erdos287.PairPrimeMoment
open scoped Classical SchwartzMap
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

def Capped (x y : ℝ) (K : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, y < n → (n:ℝ) < x → |K n| ≤ loss (log x)

def Legal (x y : ℝ) (V : Finset ℕ) (L Y : ℕ) : Prop :=
  ∀ t ∈ Ioc L Y, ∀ n ∈ V, y < ((t*n:ℕ):ℝ) ∧ ((t*n:ℕ):ℝ) < x

def inner (V : Finset ℕ) (ω : ℕ → ℂ) (K : ℕ → ℝ) (t : ℕ) :=
  ∑ n ∈ V, ω n * (K (t*n):ℂ)

variable {x y w m : ℝ} {K : ℕ → ℝ} {V : Finset ℕ} {D L Y : ℕ}
  {ω : ℕ → ℂ} {ψ : 𝓢(ℝ, ℂ)}

theorem Legal.mono (h : Legal x y V L Y) {t : ℕ} (ht : t ≤ Y) : Legal x y V L t :=
  fun _ hi => h _ (Ioc_subset_Ioc le_rfl ht hi)

theorem Packed.smooth (h : Packed x y K) (z : Strip (log x) m D V ω)
    (p : Regular ψ Y (log x) m) (b : Legal x y V L Y)
    (zero : ∀ t : ℕ, t ≤ L → ψ t = 0) :
    ‖∑ t ∈ Icc 0 Y, ψ t * inner V ω K t‖ ≤ exp (log x-16*margin (log x)) := by
  obtain ⟨ι,κ,T,a,P,v,r,e⟩ := h
  have eq : (∑ t ∈ Icc 0 Y, ψ t * inner V ω K t) =
      ∑ k ∈ T, a k * ∑ t ∈ Icc 0 Y, ψ t * (∑ n ∈ V, ω n * (P k).kernel (t*n)) := by
    simp only [inner,mul_sum]
    rw [sum_comm (s := T)]
    apply sum_congr rfl
    intro t ht
    by_cases lt : L < t
    · rw [sum_comm (s := T)]
      apply sum_congr rfl
      intro n hn
      obtain ⟨lo,hi⟩ := b t (mem_Ioc.mpr ⟨lt,(mem_Icc.mp ht).2⟩) n hn
      rw [e _ lo hi,mul_sum,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp [zero t (not_lt.mp lt)]
  rw [eq]
  apply (norm_sum_le _ _).trans
  have d : Upper (loss (log x)) (margin (log x)) := exp_upper _
  apply le_trans _ ((d.mul (exp_upper (0.9991*log x))).widen
    (by unfold margin; linarith only [z.pos] : margin (log x)+0.9991*log x ≤
      log x-16*margin (log x))).le
  apply le_trans _ (mul_le_mul_of_nonneg_right r (exp_pos _).le)
  rw [sum_mul]
  apply sum_le_sum
  intro k hk
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((v k hk).smooth z p) (norm_nonneg _)

theorem Capped.inner_bound (h : Capped x y K) (z : Strip (log x) m D V ω)
    (b : Legal x y V L Y) {t : ℕ} (ht : t ∈ Ioc L Y) :
    ‖inner V ω K t‖ ≤ exp (log x-m+4*margin (log x)) := by
  have r (n) (hn : n ∈ V) : ‖ω n * (K (t*n):ℂ)‖ ≤ loss (log x) * loss (log x) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have e := b t ht n hn
    exact mul_le_mul (z.bounded n hn) (h _ e.1 e.2) (abs_nonneg _) (exp_pos _).le
  have a : Upper (loss (log x)) (margin (log x)) := exp_upper _
  exact (sum_card_norm r).trans ((z.size.mul (a.mul a)).widen (by linarith)).le

theorem restore_split (w m : ℝ) (L Y : ℕ) (g : ℕ → ℂ) :
    (∑ t ∈ Ioc L Y, g t) =
      (∑ t ∈ Icc 0 Y, typeILongSchwartz degree (width_pos w m) L Y t * g t) +
        ∑ t ∈ Icc 0 Y, (typeILongError degree (width w m) L Y t:ℂ) * g t := by
  have ds (t : ℕ) :
      typeILongSchwartz degree (width_pos w m) L Y t +
        (typeILongError degree (width w m) L Y t:ℂ) = if L < t ∧ t ≤ Y then 1 else 0 := by
    rw [typeILongSchwartz_apply,typeILongError,Complex.ofReal_sub,add_comm,sub_add_cancel]
    split_ifs <;> simp
  have fs : (Icc 0 Y).filter (fun t => L < t ∧ t ≤ Y) = Ioc L Y := by
    ext t
    simp only [mem_Ioc,mem_filter,mem_Icc]
    omega
  rw [← sum_add_distrib]
  simp_rw [← add_mul,ds,ite_mul,one_mul,zero_mul,← sum_filter,fs]

theorem Frame.edge (z : Frame w m D) :
    Upper (2*width w m+2) (m-19*margin w) := by
  have a : 1 ≤ width w m := by
    rw [width,one_le_exp_iff]
    unfold margin
    linarith only [z.long,z.pos]
  have c : Upper 4 (margin w) := z.toRoom.const (by norm_num) (by linarith only [z.pos])
  have d : Upper (width w m) (m-20*margin w) := exp_upper _
  refine ⟨by linarith only [a],le_trans (by linarith only [a] : 2*width w m+2 ≤ 4*width w m) ?_⟩
  exact ((c.mul d).widen (by linarith)).le

theorem Capped.remove (h : Capped x y K) (z : Strip (log x) m D V ω)
    (b : Legal x y V L Y) :
    ‖∑ t ∈ Icc 0 Y, (typeILongError degree (width (log x) m) L Y t:ℂ) * inner V ω K t‖ ≤
      exp (log x-15*margin (log x)) := by
  let Z := exp (log x-m+4*margin (log x))
  have r (t : ℕ) : ‖(typeILongError degree (width (log x) m) L Y t:ℂ) * inner V ω K t‖ ≤
      |typeILongError degree (width (log x) m) L Y t| * Z := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    by_cases ht : L < t ∧ t ≤ Y
    · exact mul_le_mul_of_nonneg_left (h.inner_bound z b (mem_Ioc.mpr ht)) (abs_nonneg _)
    rw [typeILongError_eq_zero_of_not_mem degree (width_pos _ _) _ _ _ ht,abs_zero,zero_mul,zero_mul]
  apply ((norm_sum_le _ _).trans (sum_le_sum fun i _ => r i)).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (typeILongError_sum_bound degree (width_pos _ _) _ _ _)
    (by unfold Z; positivity : 0 ≤ Z)).trans
  exact ((z.toFrame.edge.mul (exp_upper _)).widen (by linarith)).le

theorem Packed.sharp (h : Packed x y K) (c : Capped x y K) (z : Strip (log x) m D V ω)
    (b : Legal x y V L Y) (e : Upper (Y:ℝ) (m+margin (log x))) :
    ‖∑ t ∈ Ioc L Y, inner V ω K t‖ ≤ exp (log x-14*margin (log x)) := by
  have s := h.smooth z (regular_long L e) b (by
    intro t ht
    rw [typeILongSchwartz_apply,typeILongCutoff_zero_left _ (width_pos _ _) (Nat.cast_le.mpr ht),
      Complex.ofReal_zero])
  rw [restore_split (log x) m L Y]
  apply (norm_add_le _ _).trans
  have r := c.remove z b
  have a : exp (log x-16*margin (log x)) ≤ exp (log x-15*margin (log x)) := by
    rw [exp_le_exp]
    unfold margin
    linarith only [z.pos]
  apply (add_le_add (s.trans a) r).trans
  exact (((exp_upper _).plus (exp_upper _) z.toRoom.two).widen (by linarith)).le

#print axioms Packed.smooth
#print axioms Capped.remove
#print axioms Packed.sharp
end Gap287.G41.Smooth
end
