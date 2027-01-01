import G41ClassicalPacket
import G41ClassicalFrame
import G41ClassicalLabels

/-! Check the entire family of first Poisson packets against the
spectral estimate. The frequency range can also be empty. -/
noncomputable section
namespace Gap287.G41.Smooth
open Real Finset Erdos287.PairPrimeMoment
open scoped Classical SchwartzMap
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} {P : Block ι} {w m : ℝ} {D Y : ℕ}
  {ψ : 𝓢(ℝ, ℂ)} {ω : ℕ → ℂ} {V : Finset ℕ}

theorem Block.Valid.spectral (u : P.Valid w) (z : Frame w m D) (neg : Bool)
    (h : 1 ≤ P.band w m) :
    Scales w (log P.d) (log P.r) (log P.C) m P.r ⌊P.band w m⌋₊
      (signNum neg P.A) (auxScale u.bpN u.fpN P.d) D P.C := by
  have mm : margin w ≤ slack w := by unfold margin slack; linarith only [z.pos]
  have nn : 0 ≤ slack w := by unfold slack; linarith only [z.pos]
  have hl (n : ℕ) (hn : 0 < n) : exp (log n-slack w) ≤ (n:ℝ) := by
    apply le_trans _ (exp_log (Nat.cast_pos.mpr hn)).le
    exact exp_le_exp.mpr (sub_le_self _ nn)
  have hu (n : ℕ) (hn : 0 < n) : Upper (n:ℝ) (log n+slack w) :=
    (cast_upper hn).widen (le_add_of_nonneg_right nn)
  have bf : auxScale u.bpN u.fpN P.d = (P.B:ℝ) * P.f * P.d := rfl
  have fh : Upper (P.f:ℝ) (margin w) := ⟨Nat.cast_nonneg _,u.smallF⟩
  have bh : Upper (P.B:ℝ) (margin w) := ⟨Nat.cast_nonneg _,u.smallB⟩
  have one : (1:ℝ) ≤ P.B*P.f := by exact_mod_cast Nat.mul_pos u.bp u.fp
  have hhi := one_le_exp_iff.mp h
  unfold Block.axis at hhi
  refine ⟨⟨z.pos,z.large,log_nonneg (by exact_mod_cast u.dp),u.qhi,u.lower,u.upper,
    z.long,?_,u.rhi,u.shi⟩,?_,?_,u.rp,hl _ u.rp,hu _ u.rp,?_,?_,?_,?_,
    by exact_mod_cast z.dp,?_,?_,by exact_mod_cast u.cp,hl _ u.cp,hu _ u.cp⟩
  · unfold margin at hhi
    linarith only [z.pos,hhi]
  · cases neg <;> simp [signNum,u.nz]
  · rw [sign_abs]
    exact Upper.widen ⟨Nat.cast_nonneg _,u.smallA⟩ mm
  · refine ⟨Nat.cast_nonneg _,(Nat.floor_le (exp_pos _).le).trans ?_⟩
    apply exp_le_exp.mpr
    unfold Block.axis freqLog margin slack
    linarith only [z.pos]
  · rw [bf]
    exact_mod_cast u.more
  · rw [bf]
    exact (hl _ u.dp).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) one)
  · rw [bf]
    apply ((bh.mul fh).mul (cast_upper u.dp)).widen
    unfold margin slack
    linarith only [z.pos]
  · exact (exp_le_exp.mpr (sub_le_sub_left mm _)).trans z.low
  exact Upper.widen ⟨Nat.cast_nonneg _,z.high⟩ (add_le_add_right mm _)

theorem Block.Valid.inside (u : P.Valid w) (z : Strip w m D V ω) :
    Inside D P.C (carry P.S ×ˢ V) := by
  intro y hy
  obtain ⟨hc,hn⟩ := mem_product.mp hy
  obtain ⟨c₁,c₂⟩ := u.cmem hc
  obtain ⟨n₁,n₂⟩ := mem_Icc.mp (z.sub hn)
  have cp : (0:ℝ) < P.C := Nat.cast_pos.mpr u.cp
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr z.dp
  change ((y.1:ℕ):ℝ) / P.C ∈ Set.Icc (1:ℝ) 4 ∧ (y.2:ℝ) / D ∈ Set.Icc (1:ℝ) 4
  rw [Set.mem_Icc,Set.mem_Icc,le_div_iff₀ cp,div_le_iff₀ cp,le_div_iff₀ dp,div_le_iff₀ dp,
    one_mul,one_mul]
  exact_mod_cast (show (P.C ≤ (y.1:ℕ) ∧ (y.1:ℕ) ≤ 4*P.C) ∧ D ≤ y.2 ∧ y.2 ≤ 4*D from
    ⟨⟨c₁,by omega⟩,n₁,n₂⟩)

theorem Block.Valid.telescope (u : P.Valid w) (z : Room w) (p : Profile ψ Y)
    (hi : Upper (Y:ℝ) (m+margin w)) {q : ℕ+} (hq : q ∈ carry P.Q)
    {i : ℕ} (ii : i ∈ P.I) (h : ℤ) (hh : |(h:ℝ)| ≤ P.band w m) (a : Option ℕ) :
    Upper ‖piece ψ (P.f*q*i) h P.C a‖ (54*margin w-(P.axis-m)) := by
  have ip := u.rp.trans_le (u.imem ii).1
  have qp : 0 < P.f*q*i := Nat.mul_pos (Nat.mul_pos u.fp q.pos) ip
  have axis : exp P.axis ≤ ((P.f*q*i:ℕ):ℝ)*P.C := by
    apply (u.axis_lower (u.qmem hq).1 (u.imem ii).1 le_rfl).trans
    have c : (q:ℕ)*(i*P.C) ≤ P.f*q*i*P.C := by
      simp only [mul_assoc]
      exact Nat.le_mul_of_pos_left _ u.fp
    exact_mod_cast c
  have e : Upper 8 (margin w) := z.const (by norm_num) (by linarith only [z.pos])
  have t : Upper |(h:ℝ)| (P.axis-m+50*margin w) := ⟨abs_nonneg _,hh⟩
  have g : 0 ≤ margin w := by unfold margin; linarith only [z.pos]
  refine ⟨norm_nonneg _,?_⟩
  cases a with
  | none =>
    exact (piece_initial p _ _ _).trans ((hi.div axis).widen (by linarith only [g])).le
  | some k =>
    have sq : exp (2*P.axis) ≤ (((P.f*q*i:ℕ):ℝ)*P.C)^2 := by
      rw [two_mul,Real.exp_add,← pow_two]
      exact pow_le_pow_left₀ (exp_pos _).le axis _
    apply (piece_difference p u.cp qp k h).trans
    exact (((((e.mul (hi.pow 2)).mul t).div sq).widen (by
      push_cast
      linarith only [g])).le)

theorem Block.Valid.row_norm (u : P.Valid w) (z : Room w) (p : Profile ψ Y)
    (hi : Upper (Y:ℝ) (m+margin w)) (neg : Bool) (a : Option ℕ)
    (q : ℕ+) (hq : q ∈ carry P.Q) (t : Row) (ht : t ∈ P.I ×ˢ Icc 1 ⌊P.band w m⌋₊) :
    ‖P.rowCoeff (P.axis-m) ψ neg a q t‖ ≤ exp (slack w) := by
  obtain ⟨it,hh⟩ := mem_product.mp ht
  have e : |(typeIFirstSignedFrequency neg t.2:ℝ)| ≤ P.band w m := by
    have h : (t.2:ℝ) ≤ P.band w m :=
      (Nat.cast_le.mpr (mem_Icc.mp hh).2).trans (Nat.floor_le (exp_pos _).le)
    cases neg <;> simpa [typeIFirstSignedFrequency] using h
  have r : Upper ‖P.α q t.1‖ (margin w) :=
    ⟨norm_nonneg _,u.rowBound q (carry_mem.mp hq) _ it⟩
  rw [Block.rowCoeff,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  refine ((((exp_upper _).mul r).mul (u.telescope z p hi hq it _ e a)).widen ?_).le
  unfold margin slack
  linarith only [z.pos]

theorem Block.Valid.cell_norm (u : P.Valid w) (z : Strip w m D V ω)
    (a : Option ℕ) (q : ℕ+) (hq : q ∈ carry P.Q) (y : Cell) (hy : y ∈ carry P.S ×ˢ V) :
    (∑ l ∈ P.L q, ‖P.cellCoeff (P.axis-m) ω a q l y‖) ≤ exp (slack w-(P.axis-m)) := by
  have r := carry_mem.mp hq
  obtain ⟨hc,hn⟩ := mem_product.mp hy
  have b : Upper ‖P.β q y.1‖ (margin w) :=
    ⟨norm_nonneg _,u.colBound q r _ (carry_mem.mp hc)⟩
  have g : Upper (∑ l ∈ P.L q, ‖P.γ q l‖) (margin w) :=
    ⟨sum_nonneg fun _ _ => norm_nonneg _,u.labels q r⟩
  have t : Upper ‖ω y.2‖ (margin w) := ⟨norm_nonneg _,z.bounded _ hn⟩
  have k : Upper ‖cut P.C a y.1‖ 0 :=
    ⟨norm_nonneg _,by rw [exp_zero]; exact cut_bound u.cp (u.cmem hc).1 a⟩
  simp only [Block.cellCoeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    ← sum_mul,← mul_sum]
  refine ((((((exp_upper _).mul b).mul g).mul t).mul k).widen ?_).le
  unfold slack margin
  linarith only [z.pos]

theorem Block.Valid.spectrum (u : P.Valid w) (z : Strip w m D V ω)
    (p : Profile ψ Y) (hi : Upper (Y:ℝ) (m+margin w)) (neg : Bool) (a : Option ℕ) :
    ‖P.sweep V (u.packet (P.axis-m) (P.band w m) ψ ω neg a)‖ ≤ exp (0.999*w) := by
  by_cases h : 1 ≤ P.band w m
  · rw [u.packet_sweep]
    have d : Upper (P.d:ℝ) (log P.d+slack w) := by
      apply (cast_upper u.dp).widen
      unfold slack
      linarith only [z.pos]
    have f : Upper (u.fpN:ℝ) (slack w) := by
      have e : Upper (P.f:ℝ) (margin w) := ⟨Nat.cast_nonneg _,u.smallF⟩
      apply e.widen
      unfold slack margin
      linarith only [z.pos]
    have freq : Icc 1 ⌊P.band w m⌋₊ ⊆ Ioc 0 ⌊P.band w m⌋₊ :=
      fun _ hx => mem_Ioc.mpr (mem_Icc.mp hx)
    have dq : dyadic P.d (carry P.Q) := fun _ hq => u.qmem hq
    exact (u.spectral z.toFrame neg h).labels (exp_upper _) (exp_upper _) d f
      u.rows freq dq (fun _ => carry P.S ×ˢ V) (fun q => P.L q)
      (P.rowCoeff (P.axis-m) ψ neg a) (P.cellCoeff (P.axis-m) ω a)
      (fun q l => signNum neg (P.b q l)) (fun _ _ => signNum neg P.a₀)
      (u.row_norm z.toRoom p hi neg a) (u.cell_norm z a) (fun _ _ => u.inside z)
  have hf : ⌊P.band w m⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge h)
  simp [Block.sweep,packet,hf,(exp_pos (0.999*w)).le]

theorem Block.Valid.main_bound (u : P.Valid w) (z : Strip w m D V ω)
    (p : Profile ψ Y) (hi : Upper (Y:ℝ) (m+margin w)) :
    ‖P.sweep V (u.approx (P.axis-m) (P.band w m) ψ ω)‖ ≤ 4 * exp (0.999*w) := by
  rw [u.mixed_sweep]
  exact mixed_bound u.cp _ (u.spectrum z p hi)

#print axioms Block.Valid.spectral
#print axioms Block.Valid.main_bound
#print axioms Block.Valid.row_norm
#print axioms Block.Valid.cell_norm
end Gap287.G41.Smooth
end
