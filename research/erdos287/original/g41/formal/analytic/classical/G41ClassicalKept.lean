import G41ClassicalRetained
import G41ClassicalSourceBox

/-! Only original accepted words need the interpretation by the
centred test. The fixed quantities take their actual G41 values,
including the possibly negative difference of shifts. -/
noncomputable section
namespace Gap287.G41.Slot.Cut
open Finset Real Setup Large
open scoped Classical
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false

variable {m l i j v : ℕ} {a : Main.Data} {A : Box m l} {C : Cut m l} {x N : ℝ}
  {tests : List (Test (Pos m l))} {q : Pos m l → ℕ}
  {t : Roots.Assignment × (Pos m l → ℕ)} {s : List ℕ}

def Kept (a : Main.Data) (v i j : ℕ) (x : ℝ) (t : Roots.Assignment × (Pos m l → ℕ))
    (s : List ℕ) : Prop :=
  Roots.Valid a v i j t.1 ∧ (primes t.2).Nodup ∧ t.2 .short = s.prod ∧
  (∃ req, Term.Allowed a v req (primes t.2).toFinset ∧ (s,late t.2) ∈ Term.words a v req t.1) ∧
  F a.b i * whole t.2 ∈ mainRange x

theorem kept {b z : ℝ} {early u adapt neg : Bool}
    (g : Genuine a.b v) (hi : i ∈ a.test.labels) (ok : Roots.Valid a v i j t.1)
    (allow : Term.Allowed a v (request a.v b z early u adapt t.2) (primes t.2).toFinset)
    (aux : auxiliary t.2 = Smooth.auxMod t.1) (sh : t.2 .short = s.prod)
    (h : accepted a v i t.1 s x b z early u adapt neg t.2) :
    Kept a v i j x t s := by
  obtain ⟨nd,_,hw,m⟩ := h
  refine ⟨ok,nd,sh,⟨_,allow,hw⟩,?_⟩
  rw [(measure g hi ok nd allow hw).1] at m
  rw [whole_eq,← auxiliary,aux,sh]
  exact m

theorem signed_range (g : Genuine a.b v) (hi : i ∈ a.test.labels)
    (hj : j ∈ a.test.labels) (ne : i ≠ j) :
    0 < (Smooth.signedRoot a.b i j).natAbs ∧
      (Smooth.signedRoot a.b i j).natAbs < a.b.c i := by
  unfold Smooth.signedRoot
  rcases lt_or_gt_of_ne ne with e|e
  · obtain ⟨d,_,_,k,_⟩ := g.strict hi hj e
    omega
  obtain ⟨d,_,_,_,k⟩ := g.strict hj hi e
  omega

set_option exponentiation.threshold 4096 in
theorem room_data (h : Marked.Height a.b.k (log x)) : Smooth.Room (log x) := by
  have hk : 10^60 ≤ a.b.k := by
    rw [a.b.size]
    exact (show (10:ℕ)^60 ≤ 11*2^200 by norm_num).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by decide)))
  have e : (10:ℝ)^60 ≤ a.b.k := by exact_mod_cast hk
  exact ⟨h.vp,by nlinarith only [e,h.guard,
    mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) a.b.k)]⟩

theorem form_sizes (g : Genuine a.b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hi : i ∈ a.test.labels) (h : Smooth.Room (log x)) (vw : a.v ≤ log x) :
    0 < F a.b i ∧ log (F a.b i) ≤ log x / 10^11 ∧
      (F a.b i:ℝ) ≤ Smooth.loss (log x) ∧ (a.b.c i:ℝ) ≤ Smooth.loss (log x) := by
  obtain ⟨fp,fu⟩ := fixedBound g big hi
  have vp : 0 < a.v := Length.logPower a.b big
  have z : log (F a.b i) ≤ Smooth.tiny (log x) :=
    ((log_le_iff_le_exp (Nat.cast_pos.mpr fp)).mpr fu).trans
      ((rpow_le_rpow vp.le vw (by norm_num)).trans (h.sublinear (by norm_num)))
  have b : Smooth.tiny (log x) ≤ log x / 10^8 := by
    unfold Smooth.tiny
    linarith only [h.pos]
  have c : (a.b.c i:ℝ) < a.v ^ (1/8:ℝ) := Setup.workingCoeff a.b big hi
  have c' : (a.b.c i:ℝ) ≤ log x :=
    (c.le.trans (rpow_le_rpow vp.le vw (by norm_num))).trans
      (rpow_le_self_of_one_le h.pos (by norm_num))
  have e : log x ≤ exp (Smooth.tiny (log x)) := by linarith only [h.small,h.pos]
  exact ⟨fp,z,(log_le_iff_le_exp (Nat.cast_pos.mpr fp)).mp (z.trans b),
    (c'.trans e).trans (exp_le_exp.mpr b)⟩

theorem Kept.scope (h : Kept a v i j x t s)
    (g : Genuine a.b v) (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hi : i ∈ a.test.labels) (room : Smooth.Room (log x)) (vw : a.v ≤ log x)
    (hm : m ≤ 5) (hl : l ≤ 10^12) (close : Within q t.2)
    (eq : auxiliary t.2 = Smooth.auxMod t.1) : Scope (log x) q := by
  obtain ⟨ok,_,sh,⟨_,_,hw⟩,main⟩ := h
  obtain ⟨fp,small,_⟩ := form_sizes g big hi room vw
  have pp : 0 < F a.b i * whole t.2 := (mem_Icc.mp (mem_sdiff.mp (mem_filter.mp main).1).1).1
  apply Slot.scope room fp small hm hl close ((range_iff pp).mp main).1
  · rw [eq]
    exact of_root ok vw
  rw [sh]
  have vp : 0 < a.v := Length.logPower a.b big
  exact (Word.shortSize vp (mem_filter.mp (mem_product.mp hw).1).1).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left vw (by norm_num)))

#print axioms kept
#print axioms signed_range
#print axioms room_data
#print axioms form_sizes
#print axioms Kept.scope
end Gap287.G41.Slot.Cut
end
