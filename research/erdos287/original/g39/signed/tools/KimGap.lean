import Erdos287.TauCetiPort.Smooth.ClassicalEquation
import Erdos287.SpectralGap.FullBand.SpectralAction
import Erdos287.SpectralProbe.SingleExchange.Support

/- This file states a single *hypothesis* about classical, smooth, square-integrable
   automorphic functions. It does not introduce an axiom or assert a Lean proof of
   the Kim–Sarnak theorem. -/
namespace Gap287
noncomputable section
open Erdos287 Erdos287.MaassPoincare Erdos287.TauCetiPort.Smooth
open Erdos287.SpectralGap.FullBand Erdos287.SpectralProbe.SingleExchange
open Erdos287.SpectralResolution MeasureTheory Set
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

def KimSarnak : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (f : UpperHalfPlane → ℂ),
    (∀ (g : effectiveGamma0 N) z, f (g • z) = f z) →
    CoordinateSmooth f → MemLp f 2 (volume.restrict (congruenceDomain N)) →
    f ≠ 0 → ∀ lam : ℝ, 0 < lam →
    (∀ z, hyperbolicLaplacian f z = (lam : ℂ) * f z) → 975 / 4096 ≤ lam

theorem edge_eq : lowerExceptionalEdge = 975 / 4096 := by
  norm_num [lowerExceptionalEdge]

theorem eigen_zero (ks : KimSarnak) {N : ℕ} (hN : 0 < N)
    (u : Lp ℂ 2 (quotientArea N)) {lam : ℝ} (hl : lam ∈ Ioo 0 lowerExceptionalEdge)
    (hg : (u, (lam : ℂ) • u) ∈ (surfaceLaplacian hN).graph) : u = 0 := by
  have h0 := hl.1.le
  have h1 : lam ≤ 1 / 4 := hl.2.le.trans (by rw [edge_eq]; norm_num)
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  have he : surfaceLaplacian hN ⟨u, hd⟩ = (lam : ℂ) • u :=
    ((LinearPMap.image_iff hd).mpr hg).symm
  let F := smallEigenvectorSmoothRepresentative hN ⟨u, hd⟩ lam h0 h1 he
  have hF : smoothL2Embedding N F = u :=
    smallEigenvectorSmoothRepresentative_embedding hN ⟨u, hd⟩ lam h0 h1 he
  by_contra hu
  have hn : F.val ≠ 0 := by
    intro e
    have e' : F = 0 := Subtype.ext e
    rw [e', map_zero] at hF
    exact hu hF.symm
  have hb := ks N hN F.val F.property.1 F.property.2.1 F.property.2.2 hn lam hl.1
    (smallEigenvectorSmoothRepresentative_laplacian hN ⟨u, hd⟩ lam h0 h1 he)
  exact (not_lt.mpr (edge_eq.le.trans hb)) hl.2

theorem no_band (ks : KimSarnak) {N : ℕ} (hN : 0 < N) (u : Lp ℂ 2 (quotientArea N)) :
    surfaceSpectralProjection hN (Ioo 0 lowerExceptionalEdge) measurableSet_Ioo u = 0 := by
  classical
  have ht : lowerExceptionalEdge < 1 / 4 := by rw [edge_eq]; norm_num
  have hcap : Ioo (0 : ℝ) lowerExceptionalEdge ∩ Icc 0 lowerExceptionalEdge =
      Ioo (0 : ℝ) lowerExceptionalEdge := inter_eq_self_of_subset_left Ioo_subset_Icc_self
  have he : surfaceSpectralProjection hN (Ioo 0 lowerExceptionalEdge) measurableSet_Ioo *
      surfaceSpectralProjection hN (Icc 0 lowerExceptionalEdge) measurableSet_Icc =
      surfaceSpectralProjection hN (Ioo 0 lowerExceptionalEdge) measurableSet_Ioo := by
    rw [← surfaceSpectralProjection_inter]
    congr 1
  rw [← he, mul_apply_eq_comp,
    finite_expansion hN lowerExceptionalEdge_pos.le ht, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hg := eigenbasis_graph hN lowerExceptionalEdge_pos.le ht i
  have hl := eigenvalues_mem_Icc hN lowerExceptionalEdge_pos.le ht i
  rw [map_smul, projection_eigengraph hN hl.1 _ hg]
  split
  · rename_i h
    apply smul_eq_zero_of_right
    exact eigen_zero ks hN _ h hg
  · rw [smul_zero]

theorem radial_gap (ks : KimSarnak) {N : ℕ} (hN : 0 < N) (s : ℝ)
    (I : Finset ℤ) (hI : ∀ n ∈ I, n ≠ 0) : RadialGap hN s I hI := by
  intro n hn
  exact no_band ks hN _

#print axioms eigen_zero
#print axioms no_band
#print axioms radial_gap
end
end Gap287
