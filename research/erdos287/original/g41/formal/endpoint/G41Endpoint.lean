import G41EndpointPrimes
import G41EndpointWeight
import G41EndpointReserve

/-! Convert the unweighted estimate on all moduli into the weighted
estimate for any reservation, including v = 1. -/
noncomputable section
namespace Gap287.G41.Endpoint
open Finset Real Marked
set_option maxHeartbeats 1800000

variable {x : ℝ} {k : ℕ}

theorem weighted (h : Height k (log x)) (xp : 0 < x) (src : Input x) (v : ℕ) :
    ∃ E : ℕ → ℝ, Weighted k v x E := by
  obtain ⟨E,hE,s⟩ := primes h xp src
  have sub : moduli v x ⊆ moduli 1 x := fun _ hq =>
    memModuli.mpr ⟨(memModuli.mp hq).1,Or.inl rfl⟩
  refine ⟨E,fun q hq => hE q (sub hq),?_⟩
  calc
    _ ≤ ∑ q ∈ moduli v x, x^(0.00005:ℝ)*E q := sum_le_sum fun q hq =>
      mul_le_mul_of_nonneg_right (weight h xp hq) (hE q (sub hq)).1
    _ = x^(0.00005:ℝ) * ∑ q ∈ moduli v x, E q := (mul_sum ..).symm
    _ ≤ x^(0.00005:ℝ) * (20000000000000 * (1+log x)^8 * x^(1-0.0005:ℝ)) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg sub
        (fun q hq _ => (hE q hq).1)).trans s) (by positivity)
    _ ≤ allowance x := reserve h xp

#print axioms weighted
end Gap287.G41.Endpoint
