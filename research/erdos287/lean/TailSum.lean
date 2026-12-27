import TailDecay

/-! Pay for all frequencies by their codes. -/
noncomputable section
namespace Gap287.G23.Tail

open Finset Real
open scoped Classical
variable {N T Q : ℕ} {H : ℝ} {A J : Finset ℕ}

theorem compression {S : Finset (ZMod Q)} [NeZero Q] {t : ℕ}
    (hn : 100 ≤ N) (ht : 1 ≤ t) (pack : ∀ z ∈ S, coded N t z)
    (f : ZMod Q → ℝ) (small : ∀ z ∈ S, f z ≤ ((N:ℝ)^(10*t))⁻¹) :
    ∑ z ∈ S, f z ≤ ((N:ℝ)^2)⁻¹ := by
  have hn' : (100:ℝ) ≤ N := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ N := by linarith
  have hn0 : (0:ℝ) < N := by linarith
  have hp : 1 ≤ N := by omega
  have bound := count_codes hp (one_le_pow₀ hp : 1 ≤ N^t) pack
  have cc : (#S:ℝ) ≤ (N:ℝ)^t*((3*(N:ℝ)^t)*(3*N)) := by exact_mod_cast bound
  calc
    _ ≤ ∑ _z ∈ S, ((N:ℝ)^(10*t))⁻¹ := sum_le_sum small
    _ = (#S:ℝ)*((N:ℝ)^(10*t))⁻¹ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc
        _ ≤ ((N:ℝ)^t*((3*(N:ℝ)^t)*(3*N)))*N^2 := mul_le_mul_of_nonneg_right cc (by positivity)
        _ = 9*((N:ℝ)^t*(N:ℝ)^t*(N:ℝ)^3) := by ring
        _ ≤ (N:ℝ)*((N:ℝ)^t*(N:ℝ)^t*(N:ℝ)^3) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (N:ℝ)^(t+t+3+1) := by simp only [pow_add, pow_one]; ring
        _ ≤ _ := pow_le_pow_right₀ hn1 (by omega)


theorem Frame.tail [NeZero T.lcmUpto] (s : Frame N T H A J) (b : Size N T H) :
    Center.tail T.lcmUpto N A < 1 := by
  let S := (univ : Finset (ZMod T.lcmUpto)).filter fun z => (N:ℝ)/16 < |(z.valMinAbs:ℝ)|
  let f := fun z : ZMod T.lcmUpto => ∏ n ∈ A, Center.factor z.valMinAbs n
  have es : ∀ z ∈ S, ∃ t ∈ Icc 1 N, coded N t z ∧ f z ≤ ((N:ℝ)^(10*t))⁻¹ :=
    fun z hz => s.estimate b z (mem_filter.mp hz).2
  choose! t ht data using es
  change ∑ z ∈ S, f z < 1
  rw [← sum_fiberwise_of_maps_to ht]
  calc
    _ ≤ ∑ _r ∈ Icc 1 N, ((N:ℝ)^2)⁻¹ := by
      refine sum_le_sum ?_
      intro r hr
      refine compression b.hn (mem_Icc.mp hr).1 ?_ f ?_
      · intro z hz
        obtain ⟨zs, eq⟩ := mem_filter.mp hz
        rw [← eq]
        exact (data z zs).1
      · intro z hz
        obtain ⟨zs, eq⟩ := mem_filter.mp hz
        rw [← eq]
        exact (data z zs).2
    _ < 1 := by
      have hn : (100:ℝ) ≤ N := by exact_mod_cast b.hn
      have hn0 : (0:ℝ) < N := by linarith
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← div_eq_mul_inv]
      exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)

#print axioms compression
#print axioms Frame.tail
end Gap287.G23.Tail
end
