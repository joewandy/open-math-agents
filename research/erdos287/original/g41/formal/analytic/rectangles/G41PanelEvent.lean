import G41PanelBinding

noncomputable section G41DetectSeed

/-! Recover the size of each actual label from its occurrence in the
first square. We bound the reduced shift by the short length divided
by the full shared modulus, including its auxiliary part. -/
namespace Gap287.G41.Detector.Sheet.Binding
open Double Double.Rates Invoice Chart Finset Real Erdos287
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

variable {I J A B Y Z : Type} {k N m n D : ℕ} {X Q S R M : ℝ}
    {o : Bars (log X)} {α : ℤ} {f : Double.Family I J}
    {p : Plans f α A Y B Z}

structure Profile (o : Bars (log X)) (Q S R M : ℝ) (N : ℕ) : Prop where
  qp : 0 < Q
  sp : 0 < S
  rp : 0 < R
  mp : 0 < M
  np : 0 < N
  column : o.B = log N + log R - 0.025*log X
  all : o.X = log S + log R - 0.025*log X
  mass : log X ≤ log M + log N + gap (log X)
  auxiliary : log Q + o.ε ≤ 0.025*log X

theorem geometry (a : Profile o Q S R M N) : Geometry o S R M N :=
  ⟨a.sp,a.rp,a.mp,a.np,by linarith only [a.column,a.all,a.mass],
    by unfold Bars.NR gap; linarith only [a.column,o.positive]⟩

structure Outer (o : Bars (log X)) (Q S : ℝ) (p : Plans f α A Y B Z) : Prop where
  common : ∀ i ∈ f.outside, Q ≤ p.q i ∧ (p.q i:ℝ) ≤ 2*Q
  shared : ∀ a ∈ f.indices, S ≤ (f.fst a).s
  left : ∀ i ∈ f.outside, ∀ b ∈ p.left.remaining i, (p.left.d i b:ℝ) ≤ 2*exp o.ε
  right : ∀ i ∈ f.outside, ∀ b ∈ p.right.remaining i, (p.right.d i b:ℝ) ≤ 2*exp o.ε

variable (p) (u : Seed f D N) (a : Atlas (Bucket X))

theorem stamp_common : ((p.plate u).stamp a).q = p.q u.i.1 := by
  change (p.q u.i.1:ℤ).natAbs = _
  rw [Int.natAbs_natCast]

theorem stamp_aux :
    ((p.plate u).stamp a).aux ≤ p.left.d u.i.1 (p.fix₁ u) * p.right.d u.i.1 (p.fix₂ u) * D := by
  let z := u.strip (p.allocation D)
  have h : ((p.plate u).stamp a).aux = z.d₁*z.d₂*u.g := by
    change (((z.d₁*Stripped.extra₁ u.active:ℕ):ℤ) *
      ((z.d₂*Stripped.extra₂ u.active:ℕ):ℤ)).natAbs = _
    rw [← Nat.cast_mul,Int.natAbs_natCast]
    calc
      _ = z.d₁*z.d₂*(Stripped.extra₁ u.active * Stripped.extra₂ u.active) := by ring
      _ = _ := by rw [Stripped.addExtras]
  rw [h]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _))
    (mem_Icc.mp u.gm).2

theorem stamp_delta :
    (f.fst u.i).s * ((p.plate u).stamp a).t.natAbs ≤ N := by
  have f₁ := (mem_Icc.mp u.lm).2.trans (Nat.div_le_self _ _)
  have f₂ := (mem_Icc.mp u.rm).2.trans (Nat.div_le_self _ _)
  have w := congrArg Int.natAbs (u.sharedShift (p.allocation D))
  rw [Int.natAbs_mul,Int.natAbs_natCast] at w
  change (f.fst u.i).s * (u.params (p.allocation D)).t.natAbs ≤ N
  rw [← w]
  omega

variable {p} (t : Invoice.Scale k X) (g : Profile o Q S R M N) (b : Outer o Q S p)

include t in
theorem small_phase (h : |(α:ℝ)| ≤ exp ((log X)^(0.1:ℝ))) :
    (α.natAbs:ℝ) ≤ small X := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  apply h.trans
  have r := horizon t
  have vp : 0 < log X := zero_lt_one.trans_le r.one
  have a : 10^14 * (log X)^(0.1:ℝ) ≤ log X := by
    rw [← Real.log_le_log_iff (by positivity) vp,
      Real.log_mul (by positivity) (by positivity),Real.log_rpow vp,Real.log_pow]
    push_cast
    linarith only [r.large,Real.log_le_self (by norm_num : (0:ℝ) ≤ 10)]
  rw [← Real.log_le_log_iff (exp_pos _) t.sp,Real.log_exp,t.log_small]
  unfold eta
  linarith only [a]

include t g b in
theorem prices (nz : α ≠ 0) (h : |(α:ℝ)| ≤ exp ((log X)^(0.1:ℝ))) :
    Range o N Q p := by
  refine ⟨g.np,nz,small_phase t h,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    rw [stamp_common]
    exact (b.common _ (f.mem.mp x.seed.mem).1).1
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    rw [stamp_common]
    obtain ⟨q,l⟩ := b.common _ (f.mem.mp x.seed.mem).1
    have c := Real.log_le_log (g.qp.trans_le q) l
    rw [Real.log_mul (by norm_num) g.qp.ne'] at c
    unfold Bars.margin
    linarith only [c,g.auxiliary,Real.log_two_lt_d9,t.huge]
  · intro y hy
    have z : 0 < (y.aux:ℝ) := Nat.cast_pos.mpr (positive y).2
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    let u := x.seed
    have i := (f.mem.mp u.mem).1
    have r := b.left _ i _ (p.valid₁ u).2
    have s := b.right _ i _ (p.valid₂ u).2
    have a := (Nat.cast_le (α:=ℝ)).mpr (stamp_aux p u (grid o N))
    rw [Nat.cast_mul,Nat.cast_mul] at a
    have d : (0:ℝ) < discard (log X) := Nat.cast_pos.mpr (Rates.divisorPos (horizon t))
    have m := Real.log_le_log z (a.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul r s (Nat.cast_nonneg _) (by positivity)) d.le))
    simp (disch := positivity) only [Real.log_mul,Real.log_exp] at m
    unfold Bars.margin
    linarith only [m,(tolerance_log t).1,t.huge,Real.log_two_lt_d9]
  intro y hy
  have z : 0 < (y.t.natAbs:ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr
    (p.good (grid o N) (D:=discard (log X)) (N:=N) hy).2.2.2)
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  have s := (Nat.cast_le (α:=ℝ)).mpr (stamp_delta p x.seed (grid o N))
  rw [Nat.cast_mul] at s
  have a := Real.log_le_log (mul_pos g.sp z)
    ((mul_le_mul_of_nonneg_right (b.shared _ x.seed.mem) z.le).trans s)
  rw [Real.log_mul g.sp.ne' z.ne'] at a
  unfold Bars.margin
  linarith only [a,g.column,g.all,t.huge]

include t g b in
theorem paid (nz : α ≠ 0) (h : |(α:ℝ)| ≤ exp ((log X)^(0.1:ℝ)))
    (c : Chosen o p) {β : ℕ → ℂ} (e : Edged o N β p)
    (l : Double.Multiplicity p.left.selected p.left.a m)
    (a : Double.Multiplicity p.right.selected p.right.a n)
    (u : (m:ℝ) ≤ Rates.weights (log X)) (v : (n:ℝ) ≤ Rates.weights (log X))
    (G : ℤ → ℂ) (G₁ : SmoothFactor (height (log X) S R M) (smoothScale (log X)) G)
    (maskFn : ℕ → ℂ) (hl : Stages.UnitMask maskFn) (C : Finset ℕ) :
    (∑ i ∈ labels o N p, ((p.sheet (grid o N) C i).signed (3*height (log X) S R M)
      maskFn (fun j => omega (height (log X) S R M) j * G j)).re) ≤
        globalCost o Q (budget o) := by
  obtain ⟨j,y,f₀⟩ := ranks (o:=o) (N:=N) (C:=C) t l a u v
  have a₀ := prices t g b nz h
  have s : 0 ≤ smoothScale (log X) := by unfold smoothScale flat; positivity
  exact packet_bound (S:=labels o N p) (P:=p.sheet (grid o N) C) (grids:=boxes o N)
    t g.qp (exp_pos _) (axes_card t) (fun _ hi => account t c a₀ e hi C)
    hl (inflow t (geometry g)) s (drift t) G₁ f₀ y

end Gap287.G41.Detector.Sheet.Binding
end G41DetectSeed
