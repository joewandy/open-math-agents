import G41ClassicalCompression

/-! A separate gate may enforce each row and column coprimality
condition. The original fibre cost suffices after either deletion. -/
noncomputable section
namespace Gap287.G41.Smooth.Rectangle
open Real Finset
open scoped Classical
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

variable {H R T : Type} (P : Rectangle H R T) {w : ℝ}

structure Paid (w : ℝ) : Prop where
  lengths : Dimensions w P.d P.r P.C
  fp : 0 < P.f
  bp : 0 < P.B
  more : 1 < P.B*P.f*P.d
  nz : P.A ≠ 0
  smallF : (P.f:ℝ) ≤ loss w
  smallB : (P.B:ℝ) ≤ loss w
  smallA : (P.A.natAbs:ℝ) ≤ loss w
  qs : ∀ h ∈ P.U, P.q h ∈ Ico P.d (2*P.d)
  rows : ∀ v ∈ P.V, P.i v ∈ Ico P.r (2*P.r)
  cols : ∀ t ∈ P.W, P.c t ∈ Ico P.C (2*P.C)
  rowBound : ∀ q ∈ P.U.image P.q, ∀ i ∈ P.V.image P.i,
    (∑ v ∈ P.V with P.i v = i, ‖P.α q v‖) ≤ loss w
  colBound : ∀ q ∈ P.U.image P.q, ∀ c ∈ P.W.image P.c,
    (∑ t ∈ P.W with P.c t = c, ‖P.β q t‖) ≤ loss w
  labels : ∀ q ∈ P.U.image P.q,
    (∑ h ∈ P.U with P.q h = q, ‖P.γ h‖) ≤ loss w

variable {P}

theorem Paid.gated (h : P.Paid w)
    (good : ∀ a ∈ P.U, ∀ v ∈ P.V, ∀ t ∈ P.W,
      (P.q a).Coprime (P.i v * P.c t) →
      P.α (P.q a) v * P.β (P.q a) t * P.γ a ≠ 0 →
        Good P.f P.B P.A P.a₀ (P.q a) (P.i v * P.c t) (P.b a)) :
    P.gated.Valid w := by
  refine ⟨h.lengths,h.fp,h.bp,h.more,h.nz,h.smallF,h.smallB,h.smallA,h.qs,h.rows,h.cols,
    ?_,?_,h.labels,?_⟩
  · intro q hq i hi
    apply le_trans _ (h.rowBound q hq i hi)
    refine sum_le_sum fun v _ => ?_
    change ‖if q.Coprime (P.i v) then P.α q v else 0‖ ≤ ‖P.α q v‖
    split
    · exact le_rfl
    rw [norm_zero]
    exact norm_nonneg _
  · intro q hq c hc
    apply le_trans _ (h.colBound q hq c hc)
    refine sum_le_sum fun t _ => ?_
    change ‖if q.Coprime (P.c t) then P.β q t else 0‖ ≤ ‖P.β q t‖
    split
    · exact le_rfl
    rw [norm_zero]
    exact norm_nonneg _
  intro a ha v hv t ht ne
  change (if (P.q a).Coprime (P.i v) then P.α (P.q a) v else 0) *
    (if (P.q a).Coprime (P.c t) then P.β (P.q a) t else 0) * P.γ a ≠ 0 at ne
  by_cases pv : (P.q a).Coprime (P.i v)
  · by_cases pt : (P.q a).Coprime (P.c t)
    · rw [ite_eq_left pv,ite_eq_left pt] at ne
      exact good a ha v hv t ht (Nat.coprime_mul_iff_right.mpr ⟨pv,pt⟩) ne
    rw [ite_eq_right pt,mul_zero,zero_mul] at ne
    exact (ne rfl).elim
  rw [ite_eq_right pv,zero_mul,zero_mul] at ne
  exact (ne rfl).elim

#print axioms Paid.gated
end Gap287.G41.Smooth.Rectangle
end
