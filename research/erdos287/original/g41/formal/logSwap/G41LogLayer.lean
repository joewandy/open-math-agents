import G41LogAtoms
import Mathlib.Topology.Order.Compact

/-! From upper-tail estimates to the closed upper level sets of a
continuous monotone test. The discrete atoms keep their boundary points. -/
noncomputable section
namespace Gap287.G41.LogSwap
open Finset Real MeasureTheory
set_option maxHeartbeats 2500000

def sample (V : ℝ) (i : ℕ) (f : ℝ → ℝ) :=
  ∑ p ∈ atom V i, 1/(p:ℝ) * f (point V p)

def area (i : ℕ) (f : ℝ → ℝ) := ∫ x in (i:ℝ)..(i:ℝ)+1, f x/x

def Fits (i : ℕ) (f : ℝ → ℝ) : Prop :=
  IntervalIntegrable (fun x => f x/x) volume (i:ℝ) ((i:ℝ)+1)

def layer (f : ℝ → ℝ) (t x : ℝ) : ℝ := if t ≤ f x then 1 else 0

variable {V ε : ℝ} {i : ℕ} {f : ℝ → ℝ}

theorem fitsOf (ip : 0 < (i:ℝ)) (fc : Continuous f) : Fits i f := by
  apply ContinuousOn.intervalIntegrable
  apply fc.continuousOn.div continuousOn_id
  intro x hx
  rw [Set.uIcc_of_le (by linarith : (i:ℝ) ≤ i+1)] at hx
  exact (ip.trans_le hx.1).ne'

theorem within (vp : 0 < V) {p : ℕ} (hp : p ∈ atom V i) :
    point V p ∈ Set.Icc (i:ℝ) (i+1) := by
  obtain ⟨_,l,h⟩ := (memAtom vp).mp hp
  exact ⟨l,h.le⟩

theorem massDiff (vp : 0 < V) (src : Input V ε) (lo : 80 ≤ i) (hi : i < 340) :
    |sample V i (fun _ => 1) - area i (fun _ => 1)| ≤ ε := by
  have same : (atom V i).filter (fun p => (i:ℝ) ≤ point V p) = atom V i :=
    filter_true_of_mem fun _ hp => (within vp hp).1
  simpa only [same,sample,area,mul_one] using src i lo hi i le_rfl (by linarith)

theorem areaMass (lo : 80 ≤ i) : area i (fun _ => 1) ≤ 1/80 := by
  have ip : (80:ℝ) ≤ i := by exact_mod_cast lo
  have h := fitsOf (i := i) (by linarith) (continuous_const (y := (1:ℝ)))
  apply le_trans (b := ∫ _ in (i:ℝ)..i+1, (1/80:ℝ))
  · apply intervalIntegral.integral_mono_on (by linarith) h intervalIntegrable_const
    intro x hx
    exact one_div_le_one_div_of_le (by norm_num) (ip.trans hx.1)
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,one_mul]

theorem sampleMass (vp : 0 < V) (src : Input V ε) (small : ε ≤ 1/100)
    (lo : 80 ≤ i) (hi : i < 340) : sample V i (fun _ => 1) ≤ 1 := by
  have h := (abs_le.mp (massDiff vp src lo hi)).2
  linarith only [h,small,areaMass lo]

theorem layerDiff (vp : 0 < V) (src : Input V ε) (ep : 0 ≤ ε) (lo : 80 ≤ i)
    (hi : i < 340) (fc : Continuous f) (fm : MonotoneOn f (Set.Icc (i:ℝ) (i+1)))
    (t : ℝ) :
    Fits i (layer f t) ∧ |sample V i (layer f t) - area i (layer f t)| ≤ ε := by
  let A := {x | t ≤ f x}
  let S := Set.Icc (i:ℝ) (i+1) ∩ A
  have hA : IsClosed A := isClosed_le continuous_const fc
  have ip : (80:ℝ) ≤ i := by exact_mod_cast lo
  have le : (i:ℝ) ≤ i+1 := by linarith
  have form : (fun x => layer f t x/x) = A.indicator (fun x : ℝ => 1/x) := by
    funext x
    by_cases b : t ≤ f x <;> simp [A,layer,Set.indicator,b]
  constructor
  · have h := fitsOf (i := i) (by linarith) (continuous_const (y := (1:ℝ)))
    unfold Fits at h ⊢
    rw [intervalIntegrable_iff] at h
    rw [form,intervalIntegrable_iff]
    exact h.indicator hA.measurableSet
  have integ : area i (layer f t) = ∫ x in S, 1/x := by
    rw [area,intervalIntegral.integral_of_le le,← integral_Icc_eq_integral_Ioc,form,
      setIntegral_indicator hA.measurableSet]
  rw [integ]
  by_cases ne : S.Nonempty
  · obtain ⟨b,hb⟩ := (isCompact_Icc.inter_right hA).exists_isLeast ne
    have mb : b ∈ Set.Icc (i:ℝ) (i+1) := hb.1.1
    have iff (x) (hx : x ∈ Set.Icc (i:ℝ) (i+1)) :
        t ≤ f x ↔ b ≤ x := ⟨fun h => hb.2 ⟨hx,h⟩,fun h => hb.1.2.trans (fm mb hx h)⟩
    have eqS : S = Set.Icc b (i+1) := by
      ext x
      exact ⟨fun h => ⟨hb.2 h,h.1.2⟩,fun h =>
        ⟨⟨mb.1.trans h.1,h.2⟩,(iff x ⟨mb.1.trans h.1,h.2⟩).mpr h.1⟩⟩
    have d : sample V i (layer f t) =
        ∑ p ∈ (atom V i).filter (fun p => b ≤ point V p), 1/(p:ℝ) := by
      rw [sample,sum_filter]
      apply sum_congr rfl
      intro p hp
      simp only [layer,iff _ (within vp hp),mul_ite,mul_one,mul_zero]
    rw [d,eqS,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le mb.2]
    exact src i lo hi b mb.1 mb.2
  have d : sample V i (layer f t) = 0 := by
    apply sum_eq_zero
    intro p hp
    have b : ¬t ≤ f (point V p) := fun h => ne ⟨_,within vp hp,h⟩
    rw [layer,if_neg b,mul_zero]
  rw [d,Set.not_nonempty_iff_eq_empty.mp ne,setIntegral_empty,sub_zero,abs_zero]
  exact ep

#print axioms fitsOf
#print axioms within
#print axioms massDiff
#print axioms areaMass
#print axioms sampleMass
#print axioms layerDiff
end Gap287.G41.LogSwap
