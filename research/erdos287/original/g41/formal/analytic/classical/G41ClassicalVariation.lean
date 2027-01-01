import G41ClassicalPoisson

/-! Separate the first Poisson coefficient by a telescoping sum in c.
No smoothness of the moduli weights is needed. -/
noncomputable section
namespace Gap287.G41.Smooth
open Finset
open scoped Classical FourierTransform SchwartzMap
set_option maxHeartbeats 2200000

def averaged (C : ℕ) (g : Option ℕ → ℂ) :=
  g none + (C:ℂ)⁻¹ * ∑ k ∈ range C, g (some k)

def cut (C : ℕ) (a : Option ℕ) (c : ℕ) : ℂ :=
  match a with
  | none => (C:ℂ) * (c:ℂ)⁻¹
  | some k => if k < c-C then (C:ℂ) * (c:ℂ)⁻¹ else 0

def rowAt (ψ : 𝓢(ℝ, ℂ)) (Q : ℕ) (h : ℤ) (c : ℕ) :=
  (Q:ℂ)⁻¹ * 𝓕 ψ ((h:ℝ)/(Q*c))

def piece (ψ : 𝓢(ℝ, ℂ)) (Q : ℕ) (h : ℤ) (C : ℕ) (a : Option ℕ) : ℂ :=
  match a with
  | none => (C:ℂ)⁻¹ * rowAt ψ Q h C
  | some k => rowAt ψ Q h (C+k+1) - rowAt ψ Q h (C+k)

variable {C c Q Y : ℕ} {ψ : 𝓢(ℝ, ℂ)} {T : ℝ}

theorem averaged_sum {ι : Type} (C : ℕ) (S : Finset ι) (g : ι → Option ℕ → ℂ) :
    (∑ x ∈ S, averaged C (g x)) = averaged C (fun a => ∑ x ∈ S, g x a) := by
  simp only [averaged,sum_add_distrib,← mul_sum]
  rw [sum_comm (s := S) (t := range C)]

theorem averaged_bound (p : 0 < C) (g : Option ℕ → ℂ) (b : ∀ a, ‖g a‖ ≤ T) :
    ‖averaged C g‖ ≤ 2 * T := by
  rw [averaged,two_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add (b _)
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  have cp : (0:ℝ) < C := by exact_mod_cast p
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun i _ => b (some i))) (inv_nonneg.mpr cp.le)).trans
  rw [sum_const,card_range,nsmul_eq_mul,inv_mul_cancel_left₀ cp.ne']

theorem cut_bound (p : 0 < C) (lo : C ≤ c) (a : Option ℕ) : ‖cut C a c‖ ≤ 1 := by
  have cp : (0:ℝ) < c := by exact_mod_cast p.trans_le lo
  have u : ‖(C:ℂ) * (c:ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_natCast,← div_eq_mul_inv,
      div_le_one cp]
    exact_mod_cast lo
  cases a with
  | none => exact u
  | some k =>
    rw [cut]
    split_ifs
    · exact u
    simp

theorem variation (ψ : 𝓢(ℝ, ℂ)) (Q : ℕ) (h : ℤ) (p : 0 < C)
    (lo : C ≤ c) (hi : c < 2*C) :
    coeff ψ (Q*c) h =
      averaged C (fun a => cut C a c * piece ψ Q h C a) := by
  have tel :
      (∑ k ∈ range C, cut C (some k) c * piece ψ Q h C (some k)) =
        (C:ℂ) * (c:ℂ)⁻¹ * (rowAt ψ Q h c - rowAt ψ Q h C) := by
    simp only [cut,piece,ite_mul,zero_mul,← sum_filter]
    have e : (range C).filter (fun k => k < c-C) = range (c-C) := by
      ext k
      simp only [mem_filter,mem_range]
      omega
    simp only [Nat.add_assoc C _ 1]
    rw [e,← mul_sum,sum_range_sub (fun k => rowAt ψ Q h (C+k)),Nat.add_sub_of_le lo,add_zero]
  have cp : (C:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have arg : coeff ψ (Q*c) h = (c:ℂ)⁻¹ * rowAt ψ Q h c := by
    rw [coeff,rowAt,Nat.cast_mul,Nat.cast_mul,mul_inv_rev,mul_assoc]
  rw [arg,averaged,tel,cut,piece]
  field_simp
  ring

theorem piece_initial (p : Profile ψ Y) (C Q : ℕ) (h : ℤ) :
    ‖piece ψ Q h C none‖ ≤ (Y:ℝ)/(Q*C) := by
  rw [piece,rowAt,norm_mul,norm_mul,norm_inv,norm_inv,Complex.norm_natCast,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (p.fourier _)
    (by positivity : (0:ℝ) ≤ (Q:ℝ)⁻¹)) (by positivity : (0:ℝ) ≤ (C:ℝ)⁻¹)).trans
  exact le_of_eq (by rw [div_eq_mul_inv,mul_inv_rev]; ring)

theorem piece_difference (p : Profile ψ Y) (cp : 0 < C) (qp : 0 < Q)
    (k : ℕ) (h : ℤ) :
    ‖piece ψ Q h C (some k)‖ ≤ 8*(Y:ℝ)^2*|(h:ℝ)| / ((Q:ℝ)*C)^2 := by
  have cp' : (0:ℝ) < C := by exact_mod_cast cp
  have qp' : (0:ℝ) < Q := by exact_mod_cast qp
  have ge : (C:ℝ) ≤ ↑(C+k:ℕ) := Nat.cast_le.mpr (by omega)
  have gt : (C:ℝ) ≤ ↑(C+k+1:ℕ) := Nat.cast_le.mpr (by omega)
  have eq : |(h:ℝ)/(Q*↑(C+k+1:ℕ)) - h/(Q*↑(C+k:ℕ))| =
      |(h:ℝ)| / ((Q:ℝ)*↑(C+k:ℕ)*↑(C+k+1:ℕ)) := by
    have u : (h:ℝ)/(Q*↑(C+k+1:ℕ)) - h/(Q*↑(C+k:ℕ)) =
        -(h:ℝ) / ((Q:ℝ)*↑(C+k:ℕ)*↑(C+k+1:ℕ)) := by
      push_cast
      field_simp
      ring
    rw [u,abs_div,abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ (Q:ℝ)*↑(C+k:ℕ)*↑(C+k+1:ℕ))]
  rw [piece,rowAt,rowAt,← mul_sub,norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (p.lipschitz _ _)
    (by positivity : (0:ℝ) ≤ (Q:ℝ)⁻¹)).trans
  rw [eq]
  calc
    _ ≤ (Q:ℝ)⁻¹ * (8*(Y:ℝ)^2*(|(h:ℝ)| / ((Q:ℝ)*C*C))) := by gcongr
    _ = _ := by field_simp

#print axioms variation
#print axioms piece_difference
end Gap287.G41.Smooth
end
