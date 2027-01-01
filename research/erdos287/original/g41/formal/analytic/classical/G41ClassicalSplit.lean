import Erdos287.RootDistributionReduction.ModerateTypeI.FirstPhaseSplit
import Erdos287.RootDistributionReduction.RamanujanBound

/-! Split the physical argument by a twisted CRT isomorphism. Each
component absorbs the inverse of the opposite factor, so that the
transformed additive characters have exactly the original frequency. -/
noncomputable section
namespace Gap287.G41.Smooth
open Finset Erdos287 Erdos287.PairPrimeMoment
open scoped Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {f d m : ℕ}

def shear (u : ZMod m) (a : IsUnit u) : ZMod m ≃ ZMod m where
  toFun z := u⁻¹*z
  invFun z := u*z
  left_inv z := by dsimp only; rw [← mul_assoc,ZMod.mul_inv_of_unit _ a,one_mul]
  right_inv z := by dsimp only; rw [← mul_assoc,ZMod.inv_mul_of_unit _ a,one_mul]

def splitArg (e : f.Coprime d) : ZMod (f*d) ≃ ZMod f × ZMod d :=
  (ZMod.chineseRemainder e).toEquiv.trans (Equiv.prodCongr
    (shear (d:ZMod f) ((ZMod.isUnit_iff_coprime _ _).mpr e.symm))
    (shear (f:ZMod d) ((ZMod.isUnit_iff_coprime _ _).mpr e)))

theorem splitArg_nat (e : f.Coprime d) (n : ℕ) :
    (d:ZMod f)*(splitArg e (n:ZMod (f*d))).1 = n ∧
      (f:ZMod d)*(splitArg e (n:ZMod (f*d))).2 = n := by
  change (d:ZMod f)*((d:ZMod f)⁻¹*(ZMod.chineseRemainder e (n:ZMod (f*d))).1) = _ ∧
    (f:ZMod d)*((f:ZMod d)⁻¹*(ZMod.chineseRemainder e (n:ZMod (f*d))).2) = _
  simp only [← mul_assoc,ZMod.coe_mul_inv_eq_one _ e.symm,ZMod.coe_mul_inv_eq_one _ e,
    one_mul,map_natCast,Prod.fst_natCast,Prod.snd_natCast,and_self]

def char (h : ℤ) [NeZero m] (x : ZMod m) : ℂ := ZMod.stdAddChar ((h:ZMod m)*x)

variable [NeZero f] [NeZero d]

theorem char_split (e : f.Coprime d) (h : ℤ) (x : ZMod (f*d)) :
    char h x = char h (splitArg e x).1 * char h (splitArg e x).2 := by
  rw [char,Kloosterman.stdAddChar_crt f d e,zmod_bezout_inverse _ _ e,
    zmod_bezout_inverse_left _ _ e]
  change _ = ZMod.stdAddChar ((h:ZMod f)*((d:ZMod f)⁻¹*(ZMod.chineseRemainder e x).1)) *
    ZMod.stdAddChar ((h:ZMod d)*((f:ZMod d)⁻¹*(ZMod.chineseRemainder e x).2))
  simp only [map_mul,map_intCast,Prod.fst_mul,Prod.snd_mul,Prod.fst_intCast,Prod.snd_intCast]
  congr 2 <;> ring

theorem char_norm (h : ℤ) (x : ZMod f) : ‖char h x‖ = 1 := Kloosterman.stdAddChar_norm _

def comparison (x : ZMod d) : ℂ := if IsUnit x then 1 / (d.totient : ℂ) else 0

def diff (a : ZMod f) (r : ZMod d) (z : ZMod f × ZMod d) : ℂ :=
  if z.1 = a then (if z.2 = r then 1 else 0) - comparison z.2 else 0

def meanChar (d : ℕ) [NeZero d] (h : ℤ) : ℂ := ∑ y : ZMod d, char h y * comparison y

theorem mean_eq (d : ℕ) [NeZero d] (h : ℤ) :
    meanChar d h = Kloosterman.sum d (h:ZMod d) 0 / (d.totient:ℂ) := by
  rw [meanChar,sum_zmod_eq_sum_units]
  · unfold Kloosterman.sum
    rw [Finset.sum_div]
    apply sum_congr (by ext u; simp)
    intro u _
    simp [char,comparison,u.isUnit,div_eq_mul_inv]
  intro z nz
  simp [comparison,nz]

theorem mean_zero (d : ℕ) [NeZero d] : meanChar d 0 = 1 := by
  have hp := Nat.totient_pos.mpr (NeZero.pos d)
  have ht : (d.totient:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [mean_eq]
  simp only [Kloosterman.sum,Int.cast_zero,zero_mul,zero_add,AddChar.map_zero_eq_one,
    sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,mul_one,div_self ht]

theorem mean_bound (d : ℕ) [NeZero d] (h : ℤ) (ne : h ≠ 0) :
    ‖meanChar d h‖ ≤ (d.divisors.card:ℝ) * h.natAbs / d.totient := by
  rw [mean_eq,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (kloosterman_zero_right_norm_le d h).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Nat.gcd_dvd_right _ _)))
    (Nat.cast_nonneg _))

theorem diff_transform (e : f.Coprime d) (a : ZMod f) (r : ZMod d) (h : ℤ) :
    (∑ x : ZMod (f*d), char h x * diff a r (splitArg e x)) =
      char h a * (char h r - meanChar d h) := by
  calc
    _ = ∑ z : ZMod f × ZMod d, char h z.1 * char h z.2 * diff a r z := by
      apply Fintype.sum_equiv (splitArg e)
      intro x
      rw [char_split e]
    _ = _ := by
      rw [Fintype.sum_prod_type,sum_eq_single_of_mem a (mem_univ _)]
      · simp only [diff,ite_true,mul_assoc,mul_sub]
        rw [sum_sub_distrib]
        simp [meanChar,mul_sum]
      intro x _ hx
      simp [diff,hx]

#print axioms splitArg_nat
#print axioms char_split
#print axioms mean_zero
#print axioms mean_bound
#print axioms diff_transform
end Gap287.G41.Smooth
end
