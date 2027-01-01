import G41HBCertificate
import G41ClassicalActual

/-! Join the scaled auxiliary residue with the signed partner residue.
The definition is total. On coprime positive moduli it is the unique
least natural representative. Neither residue is rounded. -/
noncomputable section
namespace Gap287.G41.HB.Dilated
open Finset Real
open scoped Classical
set_option maxHeartbeats 2400000

variable {B b q t F a₀ m n v i j : ℕ} {α : ℤ} {w : Main.Data}
  {E : Roots.Assignment} {Y : Finset ℕ} {x : ℝ}

def joined (B b : ℕ) (α : ℤ) (q t : ℕ) : ℕ :=
  if h : q.Coprime t then (Nat.chineseRemainder h (B*b) (α : ZMod t).val).1 else 0

theorem joined_aux (hq : q.Coprime t) : joined B b α q t ≡ B*b [MOD q] := by
  rw [joined,dite_eq_left hq]
  exact (Nat.chineseRemainder hq (B*b) (α : ZMod t).val).2.1

theorem joined_partner (pos : 0 < q*t) (hq : q.Coprime t) :
    (joined B b α q t:ℤ) ≡ α [ZMOD t] := by
  let _ : NeZero t := ⟨fun z => pos.ne' (by rw [z,mul_zero])⟩
  rw [joined,dite_eq_left hq,← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
  exact ((ZMod.natCast_eq_natCast_iff _ _ t).mpr
    (Nat.chineseRemainder hq (B*b) (α : ZMod t).val).2.2).trans (ZMod.natCast_zmod_val _)

theorem joined_lt (pos : 0 < q*t) (hq : q.Coprime t) : joined B b α q t < q*t := by
  rw [joined,dite_eq_left hq]
  exact Nat.chineseRemainder_lt_mul hq _ _ (fun z => pos.ne' (by rw [z,zero_mul]))
    (fun z => pos.ne' (by rw [z,mul_zero]))

theorem joined_coprime (pos : 0 < q*t) (hq : q.Coprime t) (aux : (B*b).Coprime q)
    (partner : α.natAbs.Coprime t) : (joined B b α q t).Coprime (q*t) := by
  rw [Nat.coprime_mul_iff_right]
  refine ⟨Nat.coprime_iff_gcd_eq_one.mpr ((joined_aux hq).gcd_eq.trans aux.gcd_eq_one),?_⟩
  have e := (ZMod.intCast_eq_intCast_iff _ _ t).mpr
    (joined_partner (B:=B) (b:=b) (α:=α) pos hq)
  rw [Int.cast_natCast] at e
  rw [← ZMod.isUnit_iff_coprime,e]
  have u := (ZMod.isUnit_iff_coprime _ _).mpr partner
  rcases Int.natAbs_eq α with h|h
  · rw [h,Int.cast_natCast]
    exact u
  rw [h,Int.cast_neg,Int.cast_natCast]
  exact u.neg

theorem joined_iff (pos : 0 < q*t) (hq : q.Coprime t) (free : B.Coprime q) :
    (n ≡ b [MOD q] ∧ ((B*n:ℕ):ℤ) ≡ α [ZMOD t]) ↔ B*n ≡ joined B b α q t [MOD q*t] := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hq]
  apply and_congr
  · exact ⟨fun h => (h.mul_left B).trans (joined_aux hq).symm,
      fun h => Nat.ModEq.cancel_left_of_coprime free.symm.gcd_eq_one (h.trans (joined_aux hq))⟩
  rw [← Int.natCast_modEq_iff]
  exact ⟨fun h => h.trans (joined_partner pos hq).symm,fun h => h.trans (joined_partner pos hq)⟩

theorem entryFormula (pos : 0 < q*t) (hq : q.Coprime t) (free : B.Coprime (q*t))
    (fixed : n ≡ a₀ [MOD F]) :
    Smooth.entry F B α a₀ q t b n =
      (if B*n ≡ joined B b α q t [MOD q*t] then (1:ℝ) else 0) -
      (if (B*n).Coprime (q*t) then ((q*t).totient:ℝ)⁻¹ else 0) := by
  unfold Smooth.entry
  apply congrArg₂ (fun x y : ℝ => x-y)
  · exact if_congr ((and_iff_right fixed).trans
      (joined_iff pos hq (Nat.coprime_mul_iff_right.mp free).1)) rfl rfl
  apply if_congr _ (one_div _) rfl
  rw [and_iff_right fixed,Nat.coprime_mul_iff_left,and_iff_right free]

theorem auxAt (u : Smooth.AuxClass w i j E b) {l : ℕ × ℕ} (hl : l ∈ E) :
    w.b.c i*b+w.b.h l.2 ≡ w.b.h i [MOD l.1] := by
  let z := Nat.chineseRemainder u.free (w.b.T i w.b.r) b
  have h := ((u.gate z.1).mpr z.2).2.1 l hl
  have d : l.1 ∣ Smooth.auxMod E :=
    dvd_prod_of_mem (fun p => p) (mem_image_of_mem Prod.fst hl)
  exact (((z.2.2.symm.of_dvd d).mul_left (w.b.c i)).add_right (w.b.h l.2)).trans h

theorem auxRoot (ok : Roots.Valid w v i j E) (u : Smooth.AuxClass w i j E b) :
    ∀ p ∈ (Smooth.auxMod E).primeFactors, ∃ t ∈ range w.b.k,
      w.b.c i*b+w.b.h t ≡ w.b.h i [MOD p] := by
  have pr : ∀ p ∈ E.image Prod.fst, Nat.Prime p := by
    intro p hp
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hp
    exact ok.pr l hl
  rw [Smooth.auxMod,Nat.primeFactors_prod pr]
  intro p hp
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hp
  exact ⟨l.2,(mem_sdiff.mp (ok.mem l hl).2).1,auxAt u hl⟩

theorem signed_iff {z : ℕ} :
    (z:ℤ) ≡ Smooth.signedRoot w.b i j [ZMOD t] ↔ z+w.b.h j ≡ w.b.h i [MOD t] := by
  rw [← Int.natCast_modEq_iff,Int.natCast_add,Smooth.signedRoot,Int.modEq_iff_dvd,
    Int.modEq_iff_dvd,sub_add_eq_sub_sub,sub_right_comm]

#print axioms joined_aux
#print axioms joined_partner
#print axioms joined_lt
#print axioms joined_coprime
#print axioms joined_iff
#print axioms entryFormula
#print axioms auxAt
#print axioms auxRoot
#print axioms signed_iff
end Gap287.G41.HB.Dilated
end
