import G41ClassicalCombination
import G41SheetRanksBase

/-! All three Type I projection costs from a single retained modulus
for each tuple. The same auxiliary modulus may have several labels. -/
noncomputable section
namespace Gap287.G41.Slot.Cut
open Real Finset Double Large Deal.BlockRank
open scoped Classical
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency false

variable {x N : ℝ} {m l : ℕ} {A : Box m l} {C : Cut m l} {a : Main.Data} {v i j : ℕ}
  {tests : List (Test (Pos m l))}

theorem limit_of_main {k Q : ℕ} (h : Marked.Height k (log x)) (hq : Q ∈ mainRange x) :
    Limit (log x) Q := by
  obtain ⟨sub,b⟩ := mem_filter.mp hq
  refine ⟨(mem_Icc.mp (mem_sdiff.mp sub).1).1,?_⟩
  exact (lt_of_not_ge b).le.trans (exp_le_exp.mpr
    (rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.03:ℝ) ≤ 0.031)))

theorem rank_loss {w : ℝ} (h : Smooth.Room w) : (LabelCount.m w:ℝ) ≤ Smooth.loss w := by
  have z := h.sublinear (by norm_num : (0.032:ℝ) ≤ 0.1)
  unfold Smooth.tiny at z
  exact (LabelCount.m_le _).trans (exp_le_exp.mpr (by linarith only [z,h.pos]))

theorem Replete.ranks (r : C.Replete A tests N)
    (room : Smooth.Room (log x)) (h : Marked.Height a.b.k (log x))
    (hm : m ≤ 5) (hl : l ≤ 10^12)
    (valid : ∀ t ∈ A, Roots.Valid a v i j t.1)
    (main : ∀ t ∈ A, Setup.F a.b i * whole t.2 ∈ mainRange x) :
    C.Ranks A (log x) := by
  have tot (t) (ht : t ∈ A) : Limit (log x)
      (Smooth.auxMod t.1 * C.i t.2 * C.c t.2) := by
    have e : whole t.2 = Smooth.auxMod t.1 * C.i t.2 * C.c t.2 := by
      rw [← C.total,(r.coeffs t ht).1,(r.coeffs t ht).2,mul_one]
    rw [← e]
    exact (limit_of_main h (main _ ht)).ofDvd (dvd_mul_left _ _)
  have vr : ∀ E ∈ A.image Prod.fst, Roots.Valid a v i j E := by
    intro E he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    exact valid _ ht
  have aux (E) (he : E ∈ A.image Prod.fst) : Limit (log x) (Smooth.auxMod E) := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    exact (tot t ht).ofDvd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have row (p) (hp : p ∈ project A C.rows) : Limit (log x) (value p C.rows) := by
    obtain ⟨t,ht,rfl⟩ := mem_project.mp hp
    rw [value_trim]
    exact (tot t ht).ofDvd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have col (p) (hp : p ∈ project A C.cols) : Limit (log x) (value p C.cols) := by
    obtain ⟨t,ht,rfl⟩ := mem_project.mp hp
    rw [value_trim]
    exact (tot t ht).ofDvd (dvd_mul_left _ _)
  have a₀ := Deal.assignmentMultiplicity (A.image Prod.fst) h vr (fun _ he => (aux _ he).2)
  have a₁ := Deal.projectMultiplicity A C.rows h hm hl
    (fun _ hp => (row _ hp).1) (fun _ hp => (row _ hp).2)
  have a₂ := Deal.projectMultiplicity A C.cols h hm hl
    (fun _ hp => (col _ hp).1) (fun _ hp => (col _ hp).2)
  refine ⟨?_,fun n => (Nat.cast_le.mpr (a₁ n)).trans (rank_loss room),
    fun n => (Nat.cast_le.mpr (a₂ n)).trans (rank_loss room)⟩
  intro n
  have b := (Nat.cast_le.mpr (a₀ n)).trans (rank_loss room)
  exact b

#print axioms limit_of_main
#print axioms rank_loss
#print axioms Replete.ranks
end Gap287.G41.Slot.Cut
end
