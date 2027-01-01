import G41FourierSlices

noncomputable section G41DetectWindow

/-! Regularity of the actual two first-frequency columns after
Mellin separation. A scalar or complex conjugation is harmless.
Each scalar bound is retained in the kernel price. -/
namespace Gap287.G41.Detector
open Finset
open scoped Classical
set_option maxHeartbeats 2400000

theorem flip_norm (b : Bool) (z : ℂ) : ‖flip b z‖ = ‖z‖ := by cases b <;> simp [flip]
theorem flip_sub (b : Bool) (z w : ℂ) : flip b (z-w) = flip b z - flip b w := by
  cases b <;> simp [flip]

theorem diff_flip (b : Bool) (f : ℤ → ℂ) (n : ℕ) :
    (Shift.diff^[n]) (fun h => flip b (f h)) = fun h => flip b ((Shift.diff^[n]) f h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext h
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    simp only [Shift.diff,flip_sub]

theorem diff_mul (c : ℂ) (f : ℤ → ℂ) (n : ℕ) :
    (Shift.diff^[n]) (fun h => c*(f h)) = fun h => c*((Shift.diff^[n]) f h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext h
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    simp only [Shift.diff,mul_sub]

variable {I : Finset ℤ} {f : ℤ → ℂ} {J U M : ℝ} (h : Shift.Window I f J U M)
include h in
theorem mirror (b : Bool) : Shift.Window I (fun k => flip b (f k)) J U M := by
  refine ⟨fun k hk => by rw [h.zero k hk,flip_zero],?_,?_⟩
  · simp only [flip_norm]
    exact h.mass
  simp only [diff_flip,flip_norm]
  exact h.eighth

include h in
theorem scaled (c : ℂ) : Shift.Window I (fun k => c*f k) J U (‖c‖ * M) := by
  refine ⟨fun k hk => by rw [h.zero k hk,mul_zero],?_,?_⟩
  · simp only [norm_mul,← mul_sum]
    exact (mul_le_mul_of_nonneg_left h.mass (norm_nonneg _)).trans_eq (by ring)
  simp only [diff_mul,norm_mul,tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left h.eighth (norm_nonneg _)).trans_eq (by ring)

include h in
theorem enlarge {A D : ℝ} (hj : 0 < J) (hu : 0 ≤ U) (hm : 0 ≤ M)
    (u : U ≤ A) (m : M ≤ D) : Shift.Window I f J A D :=
  ⟨h.zero,h.mass.trans (by gcongr),h.eighth.trans (by have := hm.trans m; gcongr)⟩

def smooth (j : ℕ) (b : Bool) (σ : ℝ) (c : ℂ) := fun i => c * Slices.sample j b σ i

theorem smooth_window (j : ℕ) (b : Bool) (σ : ℝ) (c : ℂ)
    {D : ℝ} (u : Slices.speed σ ≤ U) (m : ‖c‖ ≤ D) :
    Shift.Window (Slices.strip (Slices.size j) 0) (smooth j b σ c)
      (Slices.size j) U (D*26) := by
  have p := Slices.size_pos j
  have z : (0:ℝ) < Slices.size j := by exact_mod_cast p
  exact enlarge (scaled (Slices.sampled j b σ) c) z
    (zero_le_one.trans (Slices.speed_lo σ)) (by positivity) u (by gcongr)

def product (j : ℕ) (b : Bool) (σ τ : ℝ) (c d : ℂ) : Rectangle :=
  ⟨Slices.strip (Slices.size j) 0,Slices.strip (Slices.size j) 0,
    smooth j b σ c,smooth j b τ d⟩

structure Rect (a : Rectangle) (J U M N : ℝ) : Prop where
  left : Shift.Window a.I a.f J U M
  right : Shift.Window a.K a.g J U N
  lo : ∀ h ∈ a.I, |(h:ℝ)| ≤ 2*J
  hi : ∀ h ∈ a.K, |(h:ℝ)| ≤ 2*J

theorem int_range {n : ℕ} {k : ℤ} (h : k ∈ Slices.strip n 0) :
    |(k:ℝ)| ≤ 2*n := by
  simp only [Slices.strip,mem_Icc,Nat.cast_zero,add_zero] at h
  rw [abs_le]
  exact_mod_cast h

theorem product_rect (j : ℕ) (b : Bool) {σ τ : ℝ} {C D : ℝ} {c d : ℂ}
    (p : Slices.speed σ ≤ U) (q : Slices.speed τ ≤ U) (m : ‖c‖ ≤ C) (n : ‖d‖ ≤ D) :
    Rect (product j b σ τ c d) (Slices.size j) U (C*26) (D*26) :=
  ⟨smooth_window j b σ c p m,smooth_window j b τ d q n,
    fun _ a => int_range a,fun _ a => int_range a⟩

theorem Rect.modulated {r : Rectangle} {N V t ω : ℝ} (e : Rect r J U M N)
    (p : 1+|t|+|ω| ≤ V) (b : Bool) (s : Block) (j : ℕ) :
    ((Slices.data j s r).applyPhase b (Slices.weigh j b t ω)).Regular J U V M N (10^21) :=
  ⟨mirror e.left b,mirror e.right b,fun η => Slices.uniform j b t ω η p⟩

end Gap287.G41.Detector
end G41DetectWindow

noncomputable section G41SliceProduct

/-! Product rule on a finite integer neighbourhood. All hypotheses
are local and apply to both signs of the outer frequency. -/
namespace Gap287.G41.Slices
open Finset
open Shift
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

theorem prod_delta (f g : ℤ → ℂ) :
    diff (fun h => f h * g h) =
      (fun h => diff f h * g (h-1)) + (fun h => f h * diff g h) := by
  funext h
  simp only [diff,Pi.add_apply]
  ring

theorem add_delta (f g : ℤ → ℂ) (n : ℕ) :
    (diff^[n]) (f+g) = (diff^[n]) f + (diff^[n]) g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      Function.iterate_succ_apply',ih]
    funext h
    simp only [diff,Pi.add_apply]
    ring

theorem move_delta (f : ℤ → ℂ) (n : ℕ) :
    (diff^[n]) (fun h => f (h-1)) = fun h => (diff^[n]) f (h-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext h
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    rfl

def Controlled (n : ℕ) (h : ℤ) (f : ℤ → ℂ) (A P : ℝ) :=
  ∀ k r : ℕ, k+r ≤ n → ‖(diff^[k]) f (h-r)‖ ≤ A*P^k

variable {n : ℕ} {h : ℤ} {f g : ℤ → ℂ} {A B P Q : ℝ}

theorem Controlled.der (p : Controlled (n+1) h f A P) :
    Controlled n h (diff f) (A*P) P := by
  intro k r e
  rw [← Function.iterate_succ_apply]
  have u := p (k+1) r (by omega)
  rw [pow_succ',← mul_assoc] at u
  exact u

theorem Controlled.trim (p : Controlled (n+1) h f A P) :
    Controlled n h f A P :=
  fun k r e => p k r (by omega)

theorem Controlled.shift (p : Controlled (n+1) h f A P) :
    Controlled n h (fun h => f (h-1)) A P := by
  intro k r e
  rw [move_delta]
  simpa only [Nat.cast_add,Nat.cast_one,← sub_sub] using p k (r+1) (by omega)

theorem product_rule (n : ℕ) (a : Controlled n h f A P) (b : Controlled n h g B Q) :
    ‖(diff^[n]) (fun h => f h*g h) h‖ ≤ A*B*(P+Q)^n := by
  induction n generalizing A B f g with
  | zero =>
    have u := a 0 0 le_rfl
    have v := b 0 0 le_rfl
    simp only [Function.iterate_zero_apply,Nat.cast_zero,sub_zero,pow_zero,mul_one] at u v ⊢
    rw [norm_mul]
    exact mul_le_mul u v (norm_nonneg _) ((norm_nonneg _).trans u)
  | succ n ih =>
    rw [Function.iterate_succ_apply,prod_delta,add_delta,Pi.add_apply]
    apply (norm_add_le _ _).trans
    exact (add_le_add (ih a.der b.shift) (ih a.trim b.der)).trans_eq (by rw [pow_succ];ring)

theorem smooth_control (j : ℕ) (b : Bool) (τ : ℝ) (h : ℤ) :
    Controlled 8 h (sample j b τ) 2 (drift τ / T j) := by
  intro k r e
  apply (sampleD (delta j b) (h-r) k (profile_smooth j τ) (derivative j k (by omega) τ)).trans
  rw [step_abs,div_pow,one_pow,div_pow]
  exact le_of_eq (by ring)

def Soft (W U : ℝ) (F : ℤ → ℂ) : Prop :=
  ∀ i : ℕ, i ≤ 8 → ∀ h : ℤ, |(h:ℝ)| ≤ 10*W → ‖(diff^[i]) F h‖ ≤ (U/W)^i

theorem soft_control {j : ℕ} {W U : ℝ} (p : Soft W U f) (v : T j ≤ W)
    (y : h ∈ strip (size j) 8) :
    Controlled 8 h f 1 (U/W) := by
  have z : 2*(size j:ℝ)+8 ≤ 10*W := by
    by_cases e : j = 0
    · rw [e,T,pow_zero] at v
      have one : size j = 1 := by simp [size,e,T]
      rw [one,Nat.cast_one]
      linarith
    have r : 3/2 ≤ T j :=
      (show (3:ℝ)/2 = (3/2:ℝ)^1 by ring).le.trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    linarith only [v,r,size_hi j]
  intro i r e
  rw [one_mul]
  apply p i (by omega)
  have t : -(2*(size j:ℤ)+8) ≤ h-r ∧ h-r ≤ 2*(size j:ℤ)+8 := by
    simp only [strip,mem_Icc] at y
    omega
  exact (abs_le.mpr (by exact_mod_cast t : -(2*(size j:ℝ)+8) ≤ ((h-r:ℤ):ℝ) ∧
    ((h-r:ℤ):ℝ) ≤ 2*(size j:ℝ)+8)).trans z

end Gap287.G41.Slices
end G41SliceProduct

noncomputable section G41SliceMask

/-! The same finite slice covers the sharp core and a smooth
transition. The taper has no jumps at either signed endpoint. -/
namespace Gap287.G41.Slices
open Erdos287 Erdos287.KernelIntegrals Finset
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

theorem abs_taper (j : ℕ) (x : ℝ) : |taper j x| ≤ 1 := by
  unfold taper gate
  have a := averagedCutoff_bounds 8 (slope j*x+offset j)
  have b := averagedCutoff_bounds 8 (-2*x+4)
  rw [abs_le]
  constructor <;> linarith

def stop (W : ℝ) : ℕ := ⌊Real.log W / Real.log (3/2)⌋₊
def layers (W : ℝ) := range (stop W+1)

theorem stop_spec {W : ℝ} (h : 1 ≤ W) :
    T (stop W) ≤ W ∧ W < T (stop W+1) := by
  have b := Real.log_pos (show (1:ℝ) < 3/2 by norm_num)
  have w := zero_lt_one.trans_le h
  have p : 0 ≤ Real.log W / Real.log (3/2) :=
    div_nonneg (Real.log_nonneg h) b.le
  rw [← Real.log_le_log_iff (pos _) w,← Real.log_lt_log_iff w (pos _)]
  unfold T stop
  rw [Real.log_pow,Real.log_pow,Nat.cast_add,Nat.cast_one]
  exact ⟨(le_div_iff₀ b).mp (Nat.floor_le p),(div_lt_iff₀ b).mp (Nat.lt_floor_add_one _)⟩

theorem count {W : ℝ} (h : 1 ≤ W) : ((layers W).card : ℝ) ≤ 1+3*Real.log W := by
  have p : (1:ℝ)/3 ≤ Real.log (3/2) := by
    have z := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < ((3:ℝ)/2)⁻¹)
    rw [Real.log_inv] at z
    norm_num at z
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith
  have a := Real.log_le_log (pos _) (stop_spec h).1
  rw [T,Real.log_pow] at a
  rw [layers,card_range,Nat.cast_add,Nat.cast_one]
  linarith only [a,mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α:=ℝ) (stop W))]

theorem scale_le {W : ℝ} (h : 1 ≤ W) {j : ℕ} (v : j ∈ layers W) : T j ≤ W :=
  (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2)
    (Nat.le_of_lt_succ (mem_range.mp v))).trans (stop_spec h).1

def mask (W : ℝ) (h : ℤ) : ℂ :=
  ∑ j ∈ layers W, (taper j (|(h:ℝ)| / T j) : ℂ)

theorem int_abs {h : ℤ} (p : h ≠ 0) : 1 ≤ |(h:ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast (show 1 ≤ |h| from Int.one_le_abs p)

theorem mask_one {W : ℝ} (h : 1 ≤ W) (a : ℤ) (p : a ≠ 0) (u : |(a:ℝ)| ≤ W) :
    mask W a = 1 := by
  rw [mask,layers,← Complex.ofReal_sum,partition _ (int_abs p)
    (u.trans (stop_spec h).2.le),Complex.ofReal_one]

theorem mask_bound (W : ℝ) (a : ℤ) : ‖mask W a‖ ≤ 1 := by
  by_cases p : a = 0
  · have g (i : ℕ) : taper i (|(a:ℝ)| / T i) = 0 := left (by simp [p])
    simp [mask,g]
  rw [mask,layers,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  simp_rw [step]
  rw [sum_range_sub' (fun i => gate i (|(a:ℝ)| / T i)) (stop W+1),first (int_abs p)]
  unfold gate
  have z := averagedCutoff_bounds 8
    (slope (stop W+1) * (|(a:ℝ)| / T (stop W+1)) + offset (stop W+1))
  rw [abs_le]
  constructor <;> linarith

theorem mask_zero {W : ℝ} (h : 1 ≤ W) (a : ℤ) (u : 2*W < |(a:ℝ)|) :
    mask W a = 0 := by
  apply sum_eq_zero
  intro i hi
  rw [right ((le_div_iff₀ (pos i)).mpr (by linarith [scale_le h hi])),Complex.ofReal_zero]

theorem parts (j : ℕ) (a : ℤ) :
    (taper j (|(a:ℝ)| / T j) : ℂ) = sample j false 0 a + sample j true 0 a := by
  have step₀ (b : Bool) : sample j b 0 a = (taper j (a*delta j b):ℂ) := by
    simp [sample,profile,Erdos287.PairPrimeMoment.physicalLogPhase]
  rw [step₀,step₀]
  simp only [delta,Bool.false_eq_true,ite_false,ite_true,← mul_div_assoc,mul_one,
    mul_neg]
  rcases le_total (0:ℝ) a with ha|ha
  · rw [abs_of_nonneg ha,left (x:=-(a:ℝ)/T j) (by
        apply le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (pos j).le)
        norm_num),Complex.ofReal_zero,add_zero]
  · rw [abs_of_nonpos ha,left (x:=(a:ℝ)/T j) (by
        apply le_trans (div_nonpos_of_nonpos_of_nonneg ha (pos j).le)
        norm_num),Complex.ofReal_zero,zero_add]

theorem mask_eq (W : ℝ) (a : ℤ) :
    mask W a = ∑ j ∈ layers W, ∑ b : Bool, sample j b 0 a := by
  apply sum_congr rfl
  intro j _
  rw [parts,Fintype.sum_bool,add_comm]

end Gap287.G41.Slices
end G41SliceMask

noncomputable section G41SliceCut

/-! Multiply the signed cutoffs by a transform increment with a local
finite-difference estimate. This carries all endpoint differences. -/
namespace Gap287.G41.Slices
open Finset
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {W U Z : ℝ} {j : ℕ} {F : ℤ → ℂ}
    (v : T j ≤ W) (u : 0 ≤ U) (f : Soft W U F)

def cut (j : ℕ) (b : Bool) (F : ℤ → ℂ) (z : ℤ) := sample j b 0 z * F z

theorem cut_zero (j : ℕ) (b : Bool) (F : ℤ → ℂ) : cut j b F 0 = 0 := by
  have t : taper j 0 = 0 := left (by norm_num)
  simp [cut,sample,profile,t]

theorem cut_strip (j : ℕ) (b : Bool) (F : ℤ → ℂ) (a : ℤ)
    (p : a ∉ strip (size j) 0) : cut j b F a = 0 := by
  have h : sample j b 0 a = 0 := by
    by_contra r
    exact p (in_strip r)
  rw [cut,h,zero_mul]

include v f in
theorem cut_low (b : Bool) (a : ℤ) : ‖cut j b F a‖ ≤ 2 := by
  by_cases p : a ∈ strip (size j) 0
  · have r : a ∈ strip (size j) 8 := by
      simp only [strip,mem_Icc] at p ⊢
      omega
    have i := soft_control f v r 0 0 (by decide)
    have y := smooth_control j b 0 a 0 0 (by decide)
    simp only [Function.iterate_zero_apply,Nat.cast_zero,sub_zero,pow_zero,mul_one] at i y
    rw [cut,norm_mul]
    simpa using mul_le_mul y i (norm_nonneg _) (by norm_num)
  rw [cut_strip _ _ _ a p,norm_zero]
  norm_num

include v u in
theorem slope_cost (p : 2*(drift 0+U) ≤ Z) :
    drift 0 / T j + U / W ≤ Z / size j := by
  have w := (pos j).trans_le v
  have t : 0 < (size j:ℝ) := (pos j).trans_le (size_lo j)
  have d : 0 ≤ drift 0 := by unfold drift;positivity
  apply le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left u (pos j) v))
  rw [← add_div,div_le_div_iff₀ (pos j) t]
  exact (mul_le_mul_of_nonneg_left (size_hi j) (by positivity : 0 ≤ drift 0+U)).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right p (pos j).le))

include v u f in
theorem cut_window (b : Bool) (p : 2*(drift 0+U) ≤ Z) :
    Shift.Window (strip (size j) 0) (cut j b F) (size j) Z 26 := by
  refine ⟨cut_strip j b F,?_,?_⟩
  · apply (sum_le_card_nsmul _ _ 2 (fun a _ => cut_low v f b a)).trans
    rw [nsmul_eq_mul]
    linarith only [strip_count (size_pos j) (by decide : 0 ≤ 8)]
  rw [tsum_eq_sum (s:=strip (size j) 8) (fun h' z => by
    rw [strip_zero (cut_strip j b F) _ _ z,norm_zero])]
  apply (sum_le_card_nsmul _ _ (2 * (Z/size j)^8) ?_).trans
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (strip_count (size_pos j) le_rfl)
      (by positivity)).trans_eq (by ring)
  intro i hi
  apply (product_rule 8 (smooth_control j b 0 i) (soft_control f v hi)).trans
  rw [mul_one]
  have g := pos j
  have w := g.trans_le v
  have d : 0 ≤ drift 0 := by unfold drift;positivity
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (slope_cost v u p) 8) (by norm_num)

end Gap287.G41.Slices
end G41SliceCut

noncomputable section G41DetectDouble

/-! One pair of factors after the second square. Both signs of the
outer frequency are available, as is either side of the square. -/
namespace Gap287.G41.Detector
open Finset Slices
set_option maxHeartbeats 2600000

def unitCut (j : ℕ) (b conjugate : Bool) (F : ℤ → ℂ) (c : ℂ) (a : ℤ) :=
  flip conjugate (c * cut j b F a)

def doubleCut (j : ℕ) (b : Bool) (F G : ℤ → ℂ) (c d : ℂ) : Rectangle :=
  ⟨strip (size j) 0, strip (size j) 0, unitCut j b false F c, unitCut j b true G d⟩

variable {j : ℕ} {W U Z : ℝ} {F G : ℤ → ℂ} (v : T j ≤ W) (u : 0 ≤ U)
    (p : 2*(drift 0+U) ≤ Z) (f : Soft W U F) (g : Soft W U G)

include v u p f in
theorem unit_window (b t : Bool) {c : ℂ} {D : ℝ} (h : ‖c‖ ≤ D) :
    Shift.Window (strip (size j) 0) (unitCut j b t F c)
      (size j) Z (D*26) := by
  have d : 0 ≤ drift 0 := by unfold drift;positivity
  have x : (0:ℝ) < size j := (pos j).trans_le (size_lo j)
  refine enlarge (mirror (scaled (cut_window v u f b p) c) t) x (by linarith)
    (by positivity) le_rfl ?_
  exact mul_le_mul_of_nonneg_right h (by norm_num)

include v u p f g in
theorem double_window (b : Bool) {c d : ℂ} {A B : ℝ} (a : ‖c‖ ≤ A) (r : ‖d‖ ≤ B) :
    Rect (doubleCut j b F G c d) (size j) Z (A*26) (B*26) :=
  ⟨unit_window v u p f b false a,unit_window v u p g b true r,
    fun _ e => int_range e,fun _ e => int_range e⟩

theorem unit_null (j : ℕ) (b t : Bool) (F : ℤ → ℂ) (c : ℂ) :
    unitCut j b t F c 0 = 0 := by rw [unitCut,cut_zero,mul_zero,flip_zero]

include v f in
theorem unit_cost (b t : Bool) {c : ℂ} {A : ℝ} (a : ‖c‖ ≤ A) (i : ℤ) :
    ‖unitCut j b t F c i‖ ≤ A*2 := by
  rw [unitCut,flip_norm,norm_mul]
  exact mul_le_mul a (cut_low v f b i) (norm_nonneg _) ((norm_nonneg _).trans a)

end Gap287.G41.Detector
end G41DetectDouble
