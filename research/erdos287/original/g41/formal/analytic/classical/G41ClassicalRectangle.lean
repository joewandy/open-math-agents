import G41ClassicalDimensions
import Mathlib.Analysis.Normed.Group.Basic

/-! A Cartesian rectangle of labels. H carries the full auxiliary
assignment. R and T are arbitrary row and column label types. The
row and column weights can each depend on the auxiliary product. -/
noncomputable section
namespace Gap287.G41.Smooth
open Real Finset
open scoped Classical
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false

structure Rectangle (H R T : Type) where
  f : ℕ
  B : ℕ
  A : ℤ
  a₀ : ℕ
  d : ℕ
  r : ℕ
  C : ℕ
  U : Finset H
  V : Finset R
  W : Finset T
  q : H → ℕ
  i : R → ℕ
  c : T → ℕ
  b : H → ℕ
  α : ℕ → R → ℂ
  β : ℕ → T → ℂ
  γ : H → ℂ

namespace Rectangle
variable {H R T : Type} (P : Rectangle H R T) {w : ℝ}

def kernel (n : ℕ) : ℂ :=
  ∑ h ∈ P.U, ∑ v ∈ P.V, ∑ t ∈ P.W,
    P.α (P.q h) v * P.β (P.q h) t * P.γ h *
      (entry P.f P.B P.A P.a₀ (P.q h) (P.i v * P.c t) (P.b h) n : ℂ)

def block : Block H where
  f := P.f
  B := P.B
  A := P.A
  a₀ := P.a₀
  d := P.d
  r := P.r
  C := P.C
  Q := P.U.image P.q
  I := P.V.image P.i
  S := P.W.image P.c
  L q := P.U.filter fun h => P.q h = q
  b _ := P.b
  α q i := ∑ v ∈ P.V with P.i v = i, P.α q v
  β q c := ∑ t ∈ P.W with P.c t = c, P.β q t
  γ _ := P.γ

def gated : Rectangle H R T := {P with
  α := fun q v => if q.Coprime (P.i v) then P.α q v else 0
  β := fun q t => if q.Coprime (P.c t) then P.β q t else 0}

structure Valid (w : ℝ) : Prop where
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
  good : ∀ h ∈ P.U, ∀ v ∈ P.V, ∀ t ∈ P.W,
    P.α (P.q h) v * P.β (P.q h) t * P.γ h ≠ 0 →
      Good P.f P.B P.A P.a₀ (P.q h) (P.i v * P.c t) (P.b h)

theorem gated_kernel (n : ℕ) :
    P.gated.kernel n =
      ∑ h ∈ P.U, ∑ v ∈ P.V, ∑ t ∈ P.W,
        if (P.q h).Coprime (P.i v * P.c t) then
          P.α (P.q h) v * P.β (P.q h) t * P.γ h *
            (entry P.f P.B P.A P.a₀ (P.q h) (P.i v * P.c t) (P.b h) n : ℂ)
        else 0 := by
  simp only [kernel,gated,Nat.coprime_mul_iff_right]
  refine sum_congr rfl fun h _ => sum_congr rfl fun v _ => sum_congr rfl fun t _ => ?_
  by_cases a : (P.q h).Coprime (P.i v)
  · by_cases b : (P.q h).Coprime (P.c t)
    · rw [ite_eq_left a,ite_eq_left b,ite_eq_left (And.intro a b)]
    rw [ite_eq_right b,mul_zero,zero_mul,zero_mul,ite_eq_right (fun e : (P.q h).Coprime (P.i v) ∧ (P.q h).Coprime (P.c t) => b e.2)]
  rw [ite_eq_right a,zero_mul,zero_mul,zero_mul,ite_eq_right (fun e : (P.q h).Coprime (P.i v) ∧ (P.q h).Coprime (P.c t) => a e.1)]

variable {P}

theorem Valid.block (h : P.Valid w) : P.block.Valid w := by
  have k := h.lengths
  refine ⟨h.fp,h.bp,k.dp,k.rp,k.cp,h.more,h.nz,h.smallF,h.smallB,h.smallA,?_,?_,?_,
    k.qhi,k.rhi,k.shi,k.upper,k.lower,?_,?_,h.labels,?_⟩
  · exact image_subset_iff.mpr h.qs
  · exact image_subset_iff.mpr h.rows
  · exact image_subset_iff.mpr h.cols
  · exact fun q hq i hi => (norm_sum_le _ _).trans (h.rowBound q hq i hi)
  · exact fun q hq c hc => (norm_sum_le _ _).trans (h.colBound q hq c hc)
  intro q _ i _ c _ a ha ne
  obtain ⟨ha,eq⟩ := mem_filter.mp ha
  obtain ⟨ab,ng⟩ := mul_ne_zero_iff.mp ne
  obtain ⟨na,nb⟩ := mul_ne_zero_iff.mp ab
  obtain ⟨v,hv,va⟩ := exists_ne_zero_of_sum_ne_zero na
  obtain ⟨t,ht,tb⟩ := exists_ne_zero_of_sum_ne_zero nb
  obtain ⟨hv,iv⟩ := mem_filter.mp hv
  obtain ⟨ht,ct⟩ := mem_filter.mp ht
  have g := h.good a ha v hv t ht
  rw [eq,iv,ct] at g
  exact g (mul_ne_zero (mul_ne_zero va tb) ng)

#print axioms gated_kernel
#print axioms Valid.block
end Rectangle
end Gap287.G41.Smooth
end
