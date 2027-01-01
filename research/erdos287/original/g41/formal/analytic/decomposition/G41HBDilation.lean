import G41HBTrim

/-! Rescale the long variable by a positive integer B. The long support is
the exact image, with original class r kept as B*r modulo B*F. Thus no
unit or inverse for B modulo the fixed factor F is required. -/
noncomputable section
namespace Gap287.G41.HB.Dilated
open Finset Real Windows Separate
open scoped Classical
set_option maxHeartbeats 2400000

variable {x : ℝ} {F B k M U N : ℕ} {a c : ZMod F} {α K : ℕ → ℝ} {β : ℕ → ℕ → ℂ}

structure Matches (x : ℝ) (B M U N : ℕ) (c a : ZMod F) (m n : ℕ) : Prop where
  hm : m ∈ Icc M U
  hn : n ∈ Icc 1 N
  spread : (N:ℝ)/exp ((log x)^(0.05:ℝ)) ≤ n
  low : 256*Thin.Y x < (m:ℝ)*n
  up : (m:ℝ)*n < x
  long : (m:ZMod F) = c*a⁻¹
  short : (n:ZMod F) = a
  scaled : B*m ≡ B*(c*a⁻¹).val [MOD B*F]
  prod : ((m*n:ℕ):ZMod F) = c
  mc : m.Coprime F
  nc : n.Coprime F

theorem outside (s : Single c K) {m n : ℕ} (e : ((m*n:ℕ):ZMod F) ≠ c) : K (m*n) = 0 :=
  Classical.byContradiction fun nz => e (s _ nz)

theorem natClass [NeZero F] {m : ℕ} : m ≡ a.val [MOD F] ↔ (m:ZMod F) = a := by
  rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]

theorem scaled_iff [NeZero F] (bp : 0 < B) {m : ℕ} :
    B*m ≡ B*a.val [MOD B*F] ↔ (m:ZMod F) = a :=
  ⟨fun e => natClass.mp (Nat.ModEq.mul_left_cancel' bp.ne' e),
    fun e => (natClass.mpr e).mul_left' B⟩

theorem kept_ne {γ : ℕ → ℂ} {n : ℕ} (ne : kept x γ n ≠ 0) : γ n ≠ 0 := by
  intro e
  exact ne (by simp [kept,e])

theorem compatible [NeZero F] (bp : 0 < B) (hc : IsUnit c)
    (e : Input x a N β) (inside : Inside x M U β) {m n : ℕ}
    (hm : m ∈ Icc M U) (hn : n ∈ Icc 1 N)
    (nz : gate (c*a⁻¹) α m ≠ 0) (ok : kept x (β 1) n ≠ 0) :
    Matches x B M U N c a m n := by
  have ne := kept_ne ok
  have sc := e.fixed _ ne
  have lc : (m:ZMod F) = c*a⁻¹ := by
    by_contra he
    exact nz (ite_eq_right he)
  have prod := e.product nz ne
  have hu : IsUnit ((m:ZMod F)*n) := by rw [← Nat.cast_mul,prod]; exact hc
  exact ⟨hm,hn,(e.spread n ne).1,(inside m hm n ne).1,(inside m hm n ne).2,lc,sc,
    (scaled_iff bp).mpr lc,prod,
    (ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_left hu),
    (ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_right hu)⟩

def rows (B M U : ℕ) := (Icc M U).image (fun m => B*m)

def coeff (B : ℕ) (r : ZMod F) (α : ℕ → ℝ) (y : ℕ) :=
  if y ≡ B*r.val [MOD B*F] then α (y/B) else 0

theorem coeff_eq [NeZero F] (bp : 0 < B) (r : ZMod F) (α : ℕ → ℝ) (m : ℕ) :
    coeff B r α (B*m) = gate r α m := by
  simp only [coeff,scaled_iff bp,Nat.mul_div_cancel_left m bp,gate]

theorem pullback {A : Type} [AddCommMonoid A] (bp : 0 < B)
    (M U : ℕ) (f : ℕ → A) :
    ∑ y ∈ rows B M U, f y = ∑ m ∈ Icc M U, f (B*m) :=
  sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left bp h)

theorem atLeast (bp : 0 < B) (s : Size x M U N) : 1 ≤ (B:ℝ)*M :=
  one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr bp) (Nat.one_le_cast.mpr s.mp)

theorem support (B : ℕ) (s : Size x M U N) :
    ∀ y ∈ rows B M U, (B:ℝ)*M ≤ y ∧ (y:ℝ) ≤ 4*((B:ℝ)*M) := by
  intro y hy
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
  obtain ⟨a,b⟩ := mem_Icc.mp hm
  rw [Nat.cast_mul,mul_left_comm (4:ℝ)]
  have d : (m:ℝ) ≤ 4*M := by exact_mod_cast b.trans s.four
  exact ⟨mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left d (Nat.cast_nonneg _)⟩

theorem reserve [NeZero F] (h : Marked.Height k (log x)) (xp : 0 < x)
    (bp : 0 < B) (s : Size x M U N) (t : Square x M U α) (r : ZMod F) :
    (∑ y ∈ rows B M U, coeff B r α y^2) ≤ (B:ℝ)*M*credit x := by
  rw [pullback bp]
  simp only [coeff_eq bp]
  apply ((t.gated r).reserve s h xp).trans
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.mpr bp)) (exp_pos _).le

theorem payment (h : Marked.Height k (log x))
    (small : (B:ℝ) ≤ exp ((log x)^(0.005:ℝ))) :
    exp ((log x)^(0.036:ℝ)) * ((B:ℝ)*M*N*factor x) ≤ (M:ℝ)*N*room x := by
  have p := zero_lt_one.trans_le h.vp
  have a : 100000*(log x)^(0.036:ℝ) ≤ (log x)^(0.045:ℝ) := by
    apply (mul_le_mul_of_nonneg_right h.large.le (rpow_pos_of_pos p _).le).trans
    rw [← rpow_add p]
    exact rpow_le_rpow_of_exponent_le h.vp (by norm_num)
  calc
    _ = (M:ℝ)*N*(exp ((log x)^(0.036:ℝ)) * B * factor x) := by ring
    _ ≤ (M:ℝ)*N*(exp ((log x)^(0.036:ℝ)) * exp ((log x)^(0.005:ℝ)) * factor x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left small (exp_pos _).le) (factor_pos _).le) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [factor_eq,room,← exp_add,← exp_add,exp_le_exp]
      linarith only [a,one_le_rpow h.vp (by norm_num : (0:ℝ) ≤ 0.036),
        rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.005:ℝ) ≤ 0.036)]

section Forms
variable {b : Forms} {i j : ℕ}

theorem formBound (h : Marked.Height b.k (log x)) :
    ((b.k:ℝ)^(1000*b.k^3:ℕ)) ≤ exp ((log x)^(0.005:ℝ)) := by
  let w := (log x)^(0.001:ℝ)
  have vp := zero_lt_one.trans_le h.vp
  have kp : (0:ℝ) < b.k := by linarith only [h.kp]
  have wp : 0 < w := rpow_pos_of_pos vp _
  have kw : (b.k:ℝ) ≤ w := by
    unfold w
    rw [← log_le_log_iff kp (rpow_pos_of_pos vp _),log_rpow vp]
    nlinarith only [h.guard,h.kp,log_le_self kp.le]
  have c : log (b.k:ℝ) ≤ w := (log_le_self kp.le).trans kw
  have l : 0 ≤ log (b.k:ℝ) := log_nonneg (by linarith only [h.kp])
  have a : 1000 ≤ w := by
    unfold w
    rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos vp _),log_rpow vp]
    nlinarith only [h.guard,h.kp,log_le_self (by norm_num : (0:ℝ) ≤ 1000)]
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  push_cast
  calc
    _ ≤ w*w^3*w := by gcongr
    _ = w^5 := by ring
    _ = _ := by unfold w; rw [← rpow_mul_natCast vp.le]; norm_num

theorem shift (h : Marked.Height b.k (log x)) (hi : i ∈ range b.k) :
    (b.h i:ℝ) ≤ exp ((log x)^(0.005:ℝ)) := by
  have d : b.h i ≤ b.k^(1000*b.k^3) :=
    ((b.shortShift hi).trans ((show 11*b.S < b.D by have := b.dp; omega).trans b.db)).le
  exact (Nat.cast_le.mpr d).trans (by rw [Nat.cast_pow]; exact formBound h)

theorem slope (h : Marked.Height b.k (log x)) (hi : i ∈ range b.k) :
    (b.c i:ℝ) ≤ exp ((log x)^(0.005:ℝ)) := by
  have a : b.k^2 ≤ b.k^3 := Nat.pow_le_pow_right
    (show 0 < b.k by have := b.kLower;omega) (by decide)
  have d : b.c i ≤ b.k^(1000*b.k^3) :=
    (b.cb i hi).le.trans (Nat.pow_le_pow_right
      (show 0 < b.k by have := b.kLower;omega) (Nat.mul_le_mul_left _ a))
  exact (Nat.cast_le.mpr d).trans (by rw [Nat.cast_pow]; exact formBound h)

theorem targetBound (h : Marked.Height b.k (log x)) (hi : i ∈ range b.k)
    (hj : j ∈ range b.k) :
    |(((b.h i:ℤ) - b.h j:ℤ):ℝ)| ≤ exp ((log x)^(0.005:ℝ)) := by
  push_cast
  apply abs_le.mpr
  constructor <;> linarith only [shift h hi,shift h hj,Nat.cast_nonneg (α:=ℝ) (b.h i),
    Nat.cast_nonneg (α:=ℝ) (b.h j)]

end Forms

#print axioms outside
#print axioms scaled_iff
#print axioms compatible
#print axioms coeff_eq
#print axioms pullback
#print axioms atLeast
#print axioms support
#print axioms reserve
#print axioms payment
#print axioms slope
#print axioms targetBound
end Gap287.G41.HB.Dilated
end
