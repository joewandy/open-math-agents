import G41SieveShape

/-! Use the same Price.Curves also for large child parameters. The two
delay identities are now required without the mesh's cutoff at 10. -/
noncomputable section
namespace Gap287.G41.Rosser
open Real Price Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 3000000

structure GlobalLaw (C : Curves) : Prop where
  chart : SieveLaw C
  upper : ∀ x y, 2 ≤ x → x ≤ y →
    y*C.U y - x*C.U x = ∫ t in x-1..y-1, C.L t
  lower : ∀ x y, 2 ≤ x → x ≤ y →
    y*C.L y - x*C.L x = ∫ t in x-1..y-1, C.U t

variable {C : Curves} {x y t : ℝ}

def spread (C : Curves) (s : ℝ) := C.U s-C.L s
def G (C : Curves) (s : ℝ) := s * spread C s
private def J (C : Curves) (s : ℝ) := 2 - ∫ t in 1..s-1, spread C t
private def A (f : ℝ → ℝ) (x : ℝ) := ∫ t in 1..x, f t
private def discrepancy (C : Curves) (s : ℝ) :=
  (s-1)*J C s + A (G C) (s-1) - A (G C) s

theorem GlobalLaw.gapCont (e : GlobalLaw C) : Continuous (spread C) :=
  e.chart.uc.sub e.chart.lc

theorem GlobalLaw.cont (e : GlobalLaw C) : Continuous (G C) :=
  continuous_id.mul e.gapCont

theorem GlobalLaw.seed (e : GlobalLaw C) (l : 1 ≤ x) (h : x ≤ 2) : G C x = 2 := by
  rw [G,spread,e.chart.lower _ (by linarith) h,sub_zero,e.chart.upper _ l h]

private lemma eqJ (e : GlobalLaw C) (l : 2 ≤ x) : J C x = G C x := by
  have h := e.upper 2 x le_rfl l
  have d := e.lower 2 x le_rfl l
  rw [e.chart.upper _ (by norm_num) le_rfl,show (2:ℝ)-1 = 1 by norm_num] at h
  rw [e.chart.lower _ (by norm_num) le_rfl,show (2:ℝ)-1 = 1 by norm_num] at d
  unfold J G spread
  rw [intervalIntegral.integral_sub (e.chart.uc.intervalIntegrable _ _)
    (e.chart.lc.intervalIntegrable _ _)]
  linarith only [h,d]

private lemma primitive {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (A f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private lemma deriv (e : GlobalLaw C) (x : ℝ) :
    HasDerivAt (discrepancy C) (J C x-G C x) x := by
  have d := (hasDerivAt_id' x).sub_const 1
  have j := ((primitive e.gapCont (x-1)).comp x d).const_sub 2
  have g := ((primitive e.cont (x-1)).comp x d)
  apply (((d.mul j).add g).sub (primitive e.cont x)).congr_deriv
  simp only [Function.comp_apply]
  unfold J G A
  ring

theorem GlobalLaw.identity (e : GlobalLaw C) (l : 2 ≤ x) :
    (x-1)*G C x = ∫ t in x-1..x, G C t := by
  have cert (u : ℝ) (h : 2 ≤ u) : discrepancy C u =
      (u-1)*G C u - ∫ t in u-1..u, G C t := by
    rw [discrepancy,eqJ e h]
    unfold A
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (e.cont.intervalIntegrable 1 (u-1)) (e.cont.intervalIntegrable _ u)]
    ring
  have start : discrepancy C 2 = 0 := by
    rw [cert _ le_rfl,sub_eq_zero]
    exact gapIdentity e.chart 2 le_rfl (by norm_num)
  apply sub_eq_zero.mp
  rw [← cert x l]
  rcases l.eq_or_lt with eq|lt
  · exact eq ▸ start
  obtain ⟨y,hy,h⟩ := exists_hasDerivAt_eq_slope (discrepancy C) (fun z => J C z-G C z) lt
    (fun z _ => (deriv e z).continuousAt.continuousWithinAt) (fun z _ => deriv e z)
  rw [eqJ e hy.1.le,sub_self,start,sub_zero] at h
  exact (div_eq_zero_iff.mp h.symm).resolve_right (by linarith)

theorem GlobalLaw.gap (e : GlobalLaw C) (l : 1 ≤ x) : C.L x ≤ C.U x := by
  obtain ⟨y,hy,minimal⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr l) e.cont.continuousOn
  have pos : 0 ≤ G C y := by
    rcases le_or_gt y 2 with low|high
    · rw [e.seed hy.1 low]
      norm_num
    have le : (∫ _ in y-1..y, G C y) ≤ ∫ t in y-1..y, G C t := by
      apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (e.cont.intervalIntegrable _ _)
      intro z hz
      exact minimal (show z ∈ Icc (1:ℝ) x from ⟨by linarith [hz.1],hz.2.trans hy.2⟩)
    rw [intervalIntegral.integral_const,smul_eq_mul,show y-(y-1)=1 by ring,one_mul,
      ← e.identity high.le] at le
    apply nonneg_of_mul_nonneg_right _ (show 0 < y-2 by linarith)
    linarith only [le]
  have h : 0 ≤ G C x := pos.trans (minimal (show x ∈ Icc (1:ℝ) x from ⟨l,le_rfl⟩))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by linarith : 0 < x))

theorem GlobalLaw.gAnti (e : GlobalLaw C) (l : 1 ≤ x) (m : x ≤ y) : G C y ≤ G C x := by
  have drop {a b : ℝ} (al : 2 ≤ a) (ab : a ≤ b) : G C b ≤ G C a := by
    rw [← eqJ e (al.trans ab),← eqJ e al,J,J,
      ← intervalIntegral.integral_add_adjacent_intervals
        (e.gapCont.intervalIntegrable 1 (a-1)) (e.gapCont.intervalIntegrable _ (b-1))]
    have pos : 0 ≤ ∫ t in a-1..b-1, spread C t := by
      apply intervalIntegral.integral_nonneg (by linarith)
      intro t ht
      exact sub_nonneg.mpr (e.gap (by linarith [ht.1]))
    linarith only [pos]
  rcases le_total x 2 with small|large
  · rw [e.seed l small]
    rcases le_total y 2 with low|high
    · rw [e.seed (l.trans m) low]
    exact (drop le_rfl high).trans_eq (e.seed (by norm_num) le_rfl)
  exact drop large m

theorem GlobalLaw.contract (e : GlobalLaw C) (l : 2 ≤ x) :
    (x-1)*G C x ≤ G C (x-1) := by
  rw [e.identity l]
  have upper : (∫ t in x-1..x, G C t) ≤ ∫ _ in x-1..x, G C (x-1) :=
    intervalIntegral.integral_mono_on (by linarith) (e.cont.intervalIntegrable _ _)
      intervalIntegrable_const (fun t ht => e.gAnti (by linarith) ht.1)
  rwa [intervalIntegral.integral_const,smul_eq_mul,show x-(x-1)=1 by ring,one_mul] at upper

#print axioms GlobalLaw.gapCont
#print axioms GlobalLaw.cont
#print axioms GlobalLaw.seed
#print axioms GlobalLaw.identity
#print axioms GlobalLaw.gap
#print axioms GlobalLaw.gAnti
#print axioms GlobalLaw.contract
end Gap287.G41.Rosser
