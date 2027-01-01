import G41ClassicalMode
import G41ClassicalTruncation

/-! The smooth rectangle, before removal of the inward cutoff.
All first Poisson errors are paid without cancellation. -/
noncomputable section
namespace Gap287.G41.Smooth
open Real Finset MeasureTheory Erdos287.PairPrimeMoment
open scoped Classical SchwartzMap
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

structure Regular (ψ : 𝓢(ℝ, ℂ)) (Y : ℕ) (w m : ℝ) : Prop extends Profile ψ Y where
  high : Upper (Y:ℝ) (m+margin w)
  smooth : (∫ x : ℝ, ‖iteratedDeriv degree (ψ : ℝ → ℂ) x‖) ≤ (Y:ℝ)*(rate w m)^degree

variable {ι : Type} {P : Block ι} {w m T : ℝ} {D Y : ℕ}
    {V : Finset ℕ} {ω : ℕ → ℂ} {ψ : 𝓢(ℝ, ℂ)}

theorem width_pos (w m : ℝ) : 0 < width w m := exp_pos _

theorem regular_long (L : ℕ) (hi : Upper (Y:ℝ) (m+margin w)) :
    Regular (typeILongSchwartz degree (width_pos w m) L Y) Y w m :=
  ⟨profile_long _ _ _ _,hi,derivative_long _ _ _ _⟩

theorem Block.Valid.raw_error (u : P.Valid w) (z : Strip w m D V ω)
    (p : Regular ψ Y w m) (q : ℕ+) (hq : q ∈ carry P.Q) (l : ι) (hl : l ∈ P.L q)
    (y : Cell) (hy : y ∈ carry P.S ×ˢ V) (i : ℕ) (hi : i ∈ P.I) :
    ‖P.raw ω (fun m => ψ m) Y q l y i -
      u.approx (P.axis-m) (P.band w m) ψ ω q l y i‖ ≤
        ‖P.γ q l‖ * exp (-m+109*margin w) := by
  have ip := u.rp.trans_le (u.imem hi).1
  let : NeZero i := ⟨ip.ne'⟩
  let : NeZero P.f := ⟨u.fp.ne'⟩
  obtain ⟨hc,hn⟩ := mem_product.mp hy
  rw [u.recombine _ _ _ _ q l y i hc,Block.raw,← mul_sub,Block.weight,norm_mul]
  by_cases nz : P.α q i * P.β q y.1 * P.γ q l = 0
  · rw [nz,zero_mul,norm_zero,zero_mul]
    positivity
  have qq := carry_mem.mp hq
  have cc := carry_mem.mp hc
  have g := u.good q qq i hi y.1 cc l hl nz
  have b := (g.poisson y.2 p.toProfile (show 0 < P.band w m from exp_pos _)
      degree_two (rate_nonneg w m) p.smooth).trans
    (u.poisson_cost z.toFrame p.high
      (u.axis_lower (u.qmem hq).1 (u.imem hi).1 (u.cmem hc).1)
      (u.axis_upper z.toRoom (u.qmem hq).2 (u.imem hi).2 (u.cmem hc).2))
  rw [norm_mul,norm_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_left b (by positivity)).trans
  calc
    _ ≤ loss w * loss w * ‖P.γ q l‖ * loss w * exp (-m+106*margin w) := by
      have e := u.rowBound q qq i hi
      have f := u.colBound q qq y.1 cc
      have h := z.bounded y.2 hn
      have lp : 0 < loss w := exp_pos _
      gcongr
    _ = _ := by
      have e : exp (-m+109*margin w) =
          loss w * loss w * loss w * exp (-m+106*margin w) := by
        change _ = exp (margin w) * exp (margin w) * exp (margin w) * _
        rw [← exp_add,← exp_add,← exp_add]
        congr 1
        ring
      rw [e]
      ring

theorem sum_card_norm {κ : Type} {S : Finset κ} {g : κ → ℂ}
    (h : ∀ i ∈ S, ‖g i‖ ≤ T) :
    ‖∑ i ∈ S, g i‖ ≤ (S.card:ℝ) * T := by
  apply ((norm_sum_le _ _).trans (sum_le_sum h)).trans
  rw [sum_const,nsmul_eq_mul]

theorem Block.Valid.sweep_error (u : P.Valid w) (V : Finset ℕ)
    (g k : ℕ+ → ι → Cell → ℕ → ℂ) (ht : 0 ≤ T)
    (h : ∀ q ∈ carry P.Q, ∀ l ∈ P.L q, ∀ y ∈ carry P.S ×ˢ V, ∀ i ∈ P.I,
      ‖g q l y i - k q l y i‖ ≤ ‖P.γ q l‖ * T) :
    ‖P.sweep V g - P.sweep V k‖ ≤
      ((carry P.Q).card:ℝ) * (loss w * (((carry P.S ×ˢ V).card:ℝ) * (P.I.card*T))) := by
  simp only [Block.sweep,← sum_sub_distrib]
  apply sum_card_norm
  intro q hq
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (u.labels q (carry_mem.mp hq)) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro l hl
  have b := h q hq l hl
  apply (sum_card_norm (fun y hy => sum_card_norm (b y hy))).trans
  exact le_of_eq (by ring)

theorem Block.Valid.total_error (u : P.Valid w) (z : Strip w m D V ω)
    (p : Regular ψ Y w m) :
    ‖P.sweep V (P.raw ω (fun m => ψ m) Y) -
      P.sweep V (u.approx (P.axis-m) (P.band w m) ψ ω)‖ ≤ exp (0.8*w) := by
  have b := u.sweep_error _ _ _ (exp_pos _).le (u.raw_error z p)
  rw [card_product,Nat.cast_mul] at b
  have cq : Upper ((carry P.Q).card:ℝ) (log P.d) :=
    ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (carry_card u.qs)).trans (cast_upper u.dp).le⟩
  have cc : Upper ((carry P.S).card:ℝ) (log P.C) :=
    ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (carry_card u.cols)).trans (cast_upper u.cp).le⟩
  have ci : P.I.card ≤ P.r := by
    apply (card_le_card u.rows).trans
    rw [Nat.card_Ico]
    omega
  have cr : Upper (P.I.card:ℝ) (log P.r) :=
    ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr ci).trans (cast_upper u.rp).le⟩
  have cl : Upper (loss w) (margin w) := exp_upper _
  apply b.trans
  refine ((cq.mul (cl.mul ((cc.mul z.size).mul (cr.mul (exp_upper _))))).widen ?_).le
  have ax := u.axis_top
  unfold Block.axis at ax
  unfold margin
  linarith only [z.pos,ax,z.long]

theorem Block.Valid.smooth (u : P.Valid w) (z : Strip w m D V ω)
    (p : Regular ψ Y w m) :
    ‖∑ t ∈ Icc 0 Y, ψ t * (∑ n ∈ V, ω n * P.kernel (t*n))‖ ≤ exp (0.9991*w) := by
  rw [u.expose V ω (fun m => ψ m) Y]
  have a := u.total_error z p
  have b := u.main_bound z p.toProfile p.high
  apply (norm_le_norm_sub_add _ _).trans
  apply (add_le_add a b).trans
  have e : exp (0.8*w) ≤ exp (0.999*w) :=
    exp_le_exp.mpr (by linarith only [z.pos])
  have c : Upper 5 (margin w) := z.toRoom.const (by norm_num) (by linarith only [z.pos])
  apply le_trans _ ((c.mul (exp_upper (0.999*w))).widen
    (by unfold margin; linarith only [z.pos] : margin w+0.999*w ≤ 0.9991*w)).le
  linarith only [e]

#print axioms Block.Valid.raw_error
#print axioms Block.Valid.total_error
#print axioms Block.Valid.smooth
end Gap287.G41.Smooth
end
