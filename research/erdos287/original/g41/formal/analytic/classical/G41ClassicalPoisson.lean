import G41ClassicalLong
import G41ClassicalTail
import G41ClassicalTransform
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SignedFrequencies

/-! First Poisson summation for the centred entry. Neither the zero
frequency nor the unit average is estimated as a main term. -/
noncomputable section
namespace Gap287.G41.Smooth
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment
open scoped Classical SchwartzMap FourierTransform
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

def coeff (ψ : 𝓢(ℝ, ℂ)) (d : ℕ) (h : ℤ) :=
  (d:ℂ)⁻¹ * 𝓕 ψ ((h:ℝ)/d)

def costTail (Y : ℕ) (k H : ℝ) (r Q : ℕ) :=
  8 * (Y:ℝ) * (k * ((Q:ℝ) / H))^r * H^2

def costMean (Y : ℕ) (H : ℝ) (f d : ℕ) :=
  2 * H * ((((f*d:ℕ):ℝ)⁻¹ * Y) * ((d.divisors.card:ℝ)*H / d.totient))

def frequencies (ψ : 𝓢(ℝ, ℂ)) (H : ℝ) (f B : ℕ) (A : ℤ) (a₀ q t b n : ℕ)
    [NeZero f] [NeZero q] [NeZero t] :=
  ∑ neg : Bool, ∑ i ∈ Icc 1 ⌊H⌋₊, coeff ψ (f*(q*t)) (typeIFirstSignedFrequency neg i) *
    triple f B A a₀ q t b n (typeIFirstSignedFrequency neg i)

variable {ψ : 𝓢(ℝ, ℂ)} {f q t B a₀ b n Y r : ℕ} {A : ℤ} {k H : ℝ}
    [NeZero f] [NeZero q] [NeZero t]

theorem Good.tail (g : Good f B A a₀ q t b) (n : ℕ) (p : Profile ψ Y)
    (hp : 0 < H) (rv : 2 ≤ r) (kp : 0 ≤ k)
    (b₀ : (∫ x : ℝ, ‖iteratedDeriv r (ψ : ℝ → ℂ) x‖) ≤ (Y:ℝ)*k^r) :
    ‖(∑ m ∈ Icc 0 Y, ψ m * (entry f B A a₀ q t b (m*n):ℂ)) -
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊, coeff ψ (f*(q*t)) h * g.coef n h‖ ≤
      costTail Y k H r (f*(q*t)) := by
  simp_rw [← g.period_nat]
  apply (any_periodic_tail ψ Y (f*(q*t)) (g.period n) p.zero r rv hp).trans
  have Qp : (0:ℝ) < (f*(q*t):ℕ) := by exact_mod_cast NeZero.pos _
  apply le_trans _ (le_of_eq (show 4 * ((f*(q*t):ℕ):ℝ)⁻¹ * (Y*k^r) *
      (((f*(q*t):ℕ):ℝ)/H)^r * H^2 * (((f*(q*t):ℕ):ℝ)*2) = costTail Y k H r (f*(q*t)) from by
    rw [costTail,mul_pow]
    field_simp
    ring))
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b₀ (by positivity))
      (by positivity)) (by positivity)) (g.period_budget n)
    (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)

theorem Good.means (g : Good f B A a₀ q t b) (n : ℕ) (p : Profile ψ Y)
    (hp : 0 < H) :
    ‖(∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊, coeff ψ (f*(q*t)) h * g.coef n h) -
      frequencies ψ H f B A a₀ q t b n‖ ≤ costMean Y H f (q*t) := by
  let V := ((((f*(q*t):ℕ):ℝ)⁻¹ * Y) * (((q*t).divisors.card:ℝ)*H / (q*t).totient))
  have v : 0 ≤ V := by unfold V; positivity
  have z : (0:ℤ) ∈ DIPoisson.finiteFrequencies ⌊H⌋₊ :=
    (DIPoisson.mem_finiteFrequencies _ _).mpr (Nat.zero_le _)
  rw [← add_sum_erase _ _ z,g.coef_zero,mul_zero,zero_add,← finiteFrequencies_signed_sum,
    frequencies,← sum_sub_distrib]
  calc
    _ ≤ ∑ _neg : Bool, ∑ _i ∈ Icc 1 ⌊H⌋₊, V := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro neg _
      rw [← sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro i hi
      rw [← mul_sub,norm_mul,coeff,norm_mul,norm_inv,Complex.norm_natCast]
      have e : (typeIFirstSignedFrequency neg i).natAbs = i := by
        cases neg <;> simp [typeIFirstSignedFrequency]
      have nz : typeIFirstSignedFrequency neg i ≠ 0 :=
        Int.natAbs_pos.mp (e.symm ▸ (show 0 < i from (mem_Icc.mp hi).1))
      apply mul_le_mul (mul_le_mul_of_nonneg_left (p.fourier _) (by positivity))
        ((g.delta n nz).trans ?_) (norm_nonneg _) (by positivity)
      rw [e]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((Nat.cast_le.mpr (mem_Icc.mp hi).2).trans (Nat.floor_le hp.le)) (by positivity))
        (by positivity)
    _ ≤ _ := by
      simp only [sum_const,card_univ,Fintype.card_bool,Nat.card_Icc,Nat.add_sub_cancel,
        nsmul_eq_mul,Nat.cast_ofNat]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.floor_le hp.le)
        (by norm_num : (0:ℝ) ≤ 2)) v

theorem Good.poisson (g : Good f B A a₀ q t b) (n : ℕ) (p : Profile ψ Y)
    (hp : 0 < H) (rv : 2 ≤ r) (kp : 0 ≤ k)
    (b₀ : (∫ x : ℝ, ‖iteratedDeriv r (ψ : ℝ → ℂ) x‖) ≤ (Y:ℝ)*k^r) :
    ‖(∑ m ∈ Icc 0 Y, ψ m * (entry f B A a₀ q t b (m*n):ℂ)) -
      frequencies ψ H f B A a₀ q t b n‖ ≤ costTail Y k H r (f*(q*t)) + costMean Y H f (q*t) :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (g.tail n p hp rv kp b₀) (g.means n p hp))

#print axioms Good.tail
#print axioms Good.means
#print axioms Good.poisson
end Gap287.G41.Smooth
end
