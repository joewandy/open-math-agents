import G41HBCharacter
import Erdos287.ProgressionDivisors.Packing
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-! A fixed unit class and an extra coprimality mask in the short coefficient.
The character of the moving modulus stays nonprincipal after every twist in
the fixed class expansion, as long as the moduli are coprime. -/
noncomputable section
namespace Gap287.G41.HB.WindowII
open Finset Real WindowI
open scoped Classical
set_option maxHeartbeats 1800000

variable {q F d D : ℕ}

def joint (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ F) :
    DirichletCharacter ℂ (q*F) :=
  DirichletCharacter.changeLevel (Nat.dvd_mul_right q F) χ *
    DirichletCharacter.changeLevel (Nat.dvd_mul_left F q) ψ

private theorem lift_eval {N n : ℕ} (χ : DirichletCharacter ℂ q) (h : q ∣ N)
    (hn : n.Coprime N) :
    DirichletCharacter.changeLevel h χ (n : ZMod N) = χ (n : ZMod q) := by
  simpa only [Int.cast_natCast] using
    DirichletCharacter.changeLevel_eq_cast_of_dvd' χ h (Nat.isCoprime_iff_coprime.mpr hn)

theorem joint_apply (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ F) (n : ℕ) :
    joint χ ψ n = χ n * ψ n := by
  by_cases h : n.Coprime (q*F)
  · rw [joint,MulChar.mul_apply,lift_eval χ _ h,lift_eval ψ _ h]
  rw [(joint χ ψ).map_nonunit (fun e => h ((ZMod.isUnit_iff_coprime _ _).mp e))]
  rw [Nat.coprime_mul_iff_right] at h
  by_cases he : n.Coprime q
  · have hF : ¬ n.Coprime F := fun g => h ⟨he,g⟩
    rw [ψ.map_nonunit (fun e => hF ((ZMod.isUnit_iff_coprime _ _).mp e)),mul_zero]
  rw [χ.map_nonunit (fun e => he ((ZMod.isUnit_iff_coprime _ _).mp e)),zero_mul]

theorem joint_nonprincipal [NeZero q] (hc : q.Coprime F)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (ψ : DirichletCharacter ℂ F) :
    joint χ ψ ≠ 1 := by
  intro h
  have same : DirichletCharacter.changeLevel (Nat.dvd_mul_right q F) χ =
      DirichletCharacter.changeLevel (Nat.dvd_mul_left F q) ψ⁻¹ := by
    rw [map_inv]
    exact mul_eq_one_iff_eq_inv.mp h
  have h1 := DirichletCharacter.factorsThrough_gcd χ ψ⁻¹ same
  rw [hc.gcd_eq_one,DirichletCharacter.factorsThrough_one_iff] at h1
  exact hχ h1

/-- A complementary modulus of any size is an exact coprimality test. -/
theorem induced_eval (χ : DirichletCharacter ℂ q) (e n : ℕ) :
    DirichletCharacter.changeLevel (Nat.dvd_mul_right q e) χ (n : ZMod (q*e)) =
      if n.Coprime e then χ n else 0 := by
  have ev := joint_apply χ (1 : DirichletCharacter ℂ e) n
  rw [joint,map_one,mul_one] at ev
  rw [ev]
  by_cases he : n.Coprime e
  · rw [ite_eq_left he,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr he),mul_one]
  rw [ite_eq_right he,(1 : DirichletCharacter ℂ e).map_nonunit
    (fun h => he ((ZMod.isUnit_iff_coprime _ _).mp h)),mul_zero]

/-- Each fixed unit class costs at most the same bound as its character twists. -/
theorem class_bound [NeZero F] {a : ZMod F} (ha : IsUnit a) (s : Finset ℕ) (f : ℕ → ℂ)
    {B : ℝ} (h : ∀ ψ : DirichletCharacter ℂ F, ‖∑ n ∈ s, f n * ψ n‖ ≤ B) :
    ‖∑ n ∈ s with ((n:ℕ):ZMod F) = a, f n‖ ≤ B := by
  have key (n : ℕ) : (∑ ψ : DirichletCharacter ℂ F, ψ a⁻¹ * (f n * ψ n)) =
      if (n:ZMod F) = a then (F.totient:ℂ) * f n else 0 := by
    calc
      _ = (∑ ψ : DirichletCharacter ℂ F, ψ a⁻¹ * ψ n) * f n := by
        rw [sum_mul]
        exact sum_congr rfl fun ψ _ => by ring
      _ = _ := by
        rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha]
        by_cases he : (n:ZMod F) = a
        · rw [ite_eq_left he,ite_eq_left he.symm]
        rw [ite_eq_right he,ite_eq_right (Ne.symm he),zero_mul]
  have eq : (F.totient:ℂ) * (∑ n ∈ s with ((n:ℕ):ZMod F) = a, f n) =
      ∑ ψ : DirichletCharacter ℂ F, ψ a⁻¹ * ∑ n ∈ s, f n * ψ n := by
    rw [sum_filter,mul_sum]
    simp_rw [mul_ite,mul_zero,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun n _ => (key n).symm
  have hφ : (0:ℝ) < F.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos F))
  apply le_of_mul_le_mul_left _ hφ
  calc
    _ = ‖∑ ψ : DirichletCharacter ℂ F, ψ a⁻¹ * ∑ n ∈ s, f n * ψ n‖ := by
      rw [← eq,norm_mul,Complex.norm_natCast]
    _ ≤ ∑ _ψ : DirichletCharacter ℂ F, B := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun ψ _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans (h ψ)
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ F]

variable {x Y : ℝ} {j : ℕ} {b : Box x j}

/-- The signed short factor in a fixed unit class. No avoidance of exceptional
primes or size condition on d is imposed. -/
theorem norm_fixed [NeZero q] [NeZero F] (hx : 1 < x) (hlog : (10:ℝ)^24 ≤ log x)
    (hj : 1 ≤ j) (hj4 : j ≤ 4) (hb : b ∈ active x Y j) (hII : TypeII x j b)
    (hq : (q:ℝ)*F ≤ exp (2*(log x)^(0.1:ℝ))) (hc : q.Coprime F)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {a : ZMod F} (ha : IsUnit a)
    (hd : 1 ≤ d) (L U : ℕ) :
    ‖∑ n ∈ Icc L U with ((n:ℕ):ZMod F) = a,
      (if n.Coprime d then (coeff x j b n:ℂ) else 0) * χ n‖ ≤
      (N x j b:ℝ) * (d.divisors.card:ℝ)^2 * exp (-((log x)^(0.15:ℝ))) := by
  refine class_bound ha (Icc L U) _ fun ψ => ?_
  have hqF : ((q*F:ℕ):ℝ) ≤ exp (2*(log x)^(0.1:ℝ)) := by
    rwa [Nat.cast_mul]
  have h := norm_signed hx hlog hj hj4 hb hII hqF (joint χ ψ)
    (joint_nonprincipal hc χ hχ ψ) hd L U
  simp_rw [joint_apply,← mul_assoc] at h
  exact h

/-- A fixed interval, unit class and pre-existing coprimality test, before
applying the complementary modulus test in the conductor reduction. -/
def fixedCoeff (x : ℝ) (j : ℕ) (b : Box x j) (a : ZMod F) (D L U n : ℕ) : ℂ :=
  if n ∈ Icc L U ∧ (n:ZMod F) = a ∧ n.Coprime D then (coeff x j b n:ℂ) else 0

theorem fixed_extra (a : ZMod F) (D d L U n : ℕ) :
    (if n.Coprime d then fixedCoeff x j b a D L U n else 0) =
      fixedCoeff x j b a (D*d) L U n := by
  simp only [fixedCoeff,Nat.coprime_mul_iff_right]
  split_ifs <;> first | rfl | exfalso; tauto

theorem fixed_support (hj : 1 ≤ j) (hj4 : j ≤ 4) {a : ZMod F} {L U n : ℕ}
    (h : fixedCoeff x j b a D L U n ≠ 0) :
    n ∈ Icc (N x j b) (256 * N x j b) := by
  have nc : coeff x j b n ≠ 0 := by
    intro z
    exact h (by simp [fixedCoeff,z])
  have hs : n ∈ side b (outer j b)ᶜ :=
    supported (fun k => (Erdos287.HeathBrown.factors (cutoff x) j)[k.val]) b (outer j b)ᶜ nc
  exact mem_Icc.mpr ⟨(mem_Icc.mp hs).1,
    (mem_Icc.mp hs).2.trans (topScale b _ (slots x hj hj4))⟩

theorem fixed_norm (a : ZMod F) (D L U n : ℕ) :
    ‖fixedCoeff x j b a D L U n‖ ≤ |coeff x j b n| := by
  unfold fixedCoeff
  split
  · exact le_of_eq (by rw [Complex.norm_real,Real.norm_eq_abs])
  rw [norm_zero]
  exact abs_nonneg _

/-- The interval, residue and coprimality tests preserve every positive
integral moment estimate on the full short support. -/
theorem fixed_moment (hx : 1 ≤ x) (hj : 1 ≤ j) (hj4 : j ≤ 4)
    (hb : b ∈ active x Y j) (a : ZMod F) (D L U : ℕ) (S : Finset ℕ)
    {p : ℕ} (hp : 1 ≤ p) :
    (∑ n ∈ S, ‖fixedCoeff x j b a D L U n‖^p) ≤
      (2+log x)^(8*p) * ((256*(N x j b:ℝ)) * (1+log (256*x))^(2^(8*p):ℕ)) := by
  let A := Icc 1 (256*N x j b)
  have upper : ((256*N x j b:ℕ):ℝ) ≤ 256*x := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (lower_le hx hj hj4 hb) (by norm_num)
  have sub : S ∩ A ⊆ Icc 1 (256*N x j b) := inter_subset_right
  have hm := divisorMoment hx sub upper (WindowI.pointwise hx hj hj4 hb) p
  rw [Nat.cast_mul,Nat.cast_ofNat] at hm
  calc
    _ = ∑ n ∈ S ∩ A, ‖fixedCoeff x j b a D L U n‖^p := by
      symm
      refine sum_subset inter_subset_left fun n hs ht => ?_
      have z : fixedCoeff x j b a D L U n = 0 := by
        by_contra h
        have hA : n ∈ A := Icc_subset_Icc (positiveN x j b) le_rfl (fixed_support hj hj4 h)
        exact ht (mem_inter.mpr ⟨hs,hA⟩)
      rw [z,norm_zero,zero_pow (Nat.ne_of_gt hp)]
    _ ≤ ∑ n ∈ S ∩ A, |coeff x j b n|^p :=
      sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (fixed_norm a D L U n) p
    _ ≤ _ := hm

theorem joint_size (hr : (q:ℝ) ≤ exp ((log x)^(0.1:ℝ)))
    (hF : (F:ℝ) ≤ exp ((log x)^(0.1:ℝ))) :
    (q:ℝ)*F ≤ exp (2*(log x)^(0.1:ℝ)) := by
  rw [two_mul,exp_add]
  exact mul_le_mul hr hF (Nat.cast_nonneg _) (exp_pos _).le

theorem norm_fixed_prefix [NeZero q] [NeZero F] (hx : 1 < x) (hlog : (10:ℝ)^24 ≤ log x)
    (hj : 1 ≤ j) (hj4 : j ≤ 4) (hb : b ∈ active x Y j) (hII : TypeII x j b)
    (hq : (q:ℝ)*F ≤ exp (2*(log x)^(0.1:ℝ))) (hc : q.Coprime F)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {a : ZMod F} (ha : IsUnit a)
    (hD : 1 ≤ D) (hd : 1 ≤ d) (L U V : ℕ) :
    ‖∑ n ∈ Icc 1 V, (if n.Coprime d then fixedCoeff x j b a D L U n else 0) * χ n‖ ≤
      ((N x j b:ℝ) * (D.divisors.card:ℝ)^2 * exp (-((log x)^(0.15:ℝ)))) *
        (d.divisors.card:ℝ)^2 := by
  have h := norm_fixed hx hlog hj hj4 hb hII hq hc χ hχ ha
    (d := D*d) (Nat.mul_pos hD hd) (max 1 L) (min V U)
  have eq : Icc (max 1 L) (min V U) = (Icc 1 V).filter (fun n => n ∈ Icc L U) := by
    ext n
    rw [mem_filter,mem_Icc,mem_Icc,mem_Icc,max_le_iff,le_min_iff]
    tauto
  rw [eq,filter_filter,sum_filter] at h
  refine le_trans ?_ (h.trans ?_)
  · apply le_of_eq
    congr 1
    refine sum_congr rfl fun n _ => ?_
    simp only [fixedCoeff,Nat.coprime_mul_iff_right,ite_mul,zero_mul]
    split_ifs <;> first | rfl | exfalso; tauto
  have cp : ((D*d).divisors.card:ℝ) ≤ (D.divisors.card:ℝ)*d.divisors.card := by
    exact_mod_cast Erdos287.ProgressionDivisors.card_divisors_mul_le D d
  calc
    _ ≤ (N x j b:ℝ) * ((D.divisors.card:ℝ)*d.divisors.card)^2 *
        exp (-((log x)^(0.15:ℝ))) := by gcongr
    _ = _ := by ring

/-- The complete modulus q*d may be large. Only the inducing modulus q
times the fixed modulus F is bounded. -/
theorem norm_fixed_induced [NeZero q] [NeZero F] (hx : 1 < x) (hlog : (10:ℝ)^24 ≤ log x)
    (hj : 1 ≤ j) (hj4 : j ≤ 4) (hb : b ∈ active x Y j) (hII : TypeII x j b)
    (hq : (q:ℝ)*F ≤ exp (2*(log x)^(0.1:ℝ))) (hc : q.Coprime F)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {a : ZMod F} (ha : IsUnit a)
    (hD : 1 ≤ D) (hd : 1 ≤ d) (L U V : ℕ) :
    ‖∑ n ∈ Icc 1 V, fixedCoeff x j b a D L U n *
      DirichletCharacter.changeLevel (Nat.dvd_mul_right q d) χ (n : ZMod (q*d))‖ ≤
      ((N x j b:ℝ) * (D.divisors.card:ℝ)^2 * exp (-((log x)^(0.15:ℝ)))) *
        (d.divisors.card:ℝ)^2 := by
  simpa only [induced_eval,mul_ite,ite_mul,mul_zero,zero_mul] using
    norm_fixed_prefix hx hlog hj hj4 hb hII hq hc χ hχ ha hD hd L U V

/-- With no fixed class this is uniform over all small moduli. -/
theorem norm_prefix [NeZero q] (hx : 1 < x) (hlog : (10:ℝ)^24 ≤ log x)
    (hj : 1 ≤ j) (hj4 : j ≤ 4) (hb : b ∈ active x Y j) (hII : TypeII x j b)
    (hq : (q:ℝ) ≤ exp (2*(log x)^(0.1:ℝ))) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hD : 1 ≤ D) (hd : 1 ≤ d) (L U V : ℕ) :
    ‖∑ n ∈ Icc 1 V, (if n.Coprime d then
      (if n ∈ Icc L U ∧ n.Coprime D then (coeff x j b n:ℂ) else 0) else 0) * χ n‖ ≤
      ((N x j b:ℝ) * (D.divisors.card:ℝ)^2 * exp (-((log x)^(0.15:ℝ)))) *
        (d.divisors.card:ℝ)^2 := by
  have hq1 : (q:ℝ)*((1:ℕ):ℝ) ≤ exp (2*(log x)^(0.1:ℝ)) := by simpa using hq
  have he (n : ℕ) : (n:ZMod 1) = 1 := Subsingleton.elim _ _
  simpa only [fixedCoeff,he,true_and] using
    norm_fixed_prefix hx hlog hj hj4 hb hII hq1 (Nat.coprime_one_right q) χ hχ
      (a := (1:ZMod 1)) isUnit_one hD hd L U V

#print axioms joint_apply
#print axioms joint_nonprincipal
#print axioms induced_eval
#print axioms class_bound
#print axioms norm_fixed
#print axioms fixed_extra
#print axioms fixed_support
#print axioms fixed_moment
#print axioms joint_size
#print axioms norm_fixed_prefix
#print axioms norm_fixed_induced
#print axioms norm_prefix
end Gap287.G41.HB.WindowII
end
