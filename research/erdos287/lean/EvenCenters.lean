import EvenWindow
import Geometry

/-! The neighbours of every chosen cube divide Q, including the
possible overlap at 3 in the cubic factorization. -/

noncomputable section
namespace Gap287.G23.EvenPower
open Finset Five LevelClear Real
open scoped Classical

variable {N p j k n y : ℕ} {u : ℝ}

theorem cubic_size (s : Scale (log N) u) (le : y^3 ≤ N) :
    ((4*y^2:ℕ):ℝ) ≤ (N:ℝ)^(0.99:ℝ) := by
  have np : (0:ℝ) < N := by linarith only [(basis s).N_big]
  have big : (64:ℝ)^2 ≤ N := by
    have high := s.large
    unfold ell at high
    linarith only [high,log_le_sub_one_of_pos s.lp,log_le_sub_one_of_pos np]
  have h : (64:ℝ) ≤ (N:ℝ)^(0.5:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 2 ≠ 0)).mp
    rwa [← rpow_mul_natCast np.le,show (0.5:ℝ)*↑(2:ℕ)=1 by norm_num,rpow_one]
  have cmp : (64:ℝ) ≤ (N:ℝ)^(0.97:ℝ) :=
    h.trans (rpow_le_rpow_of_exponent_le (by linarith only [big]) (by norm_num))
  have cast : (y:ℝ)^3 ≤ N := by exact_mod_cast le
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  push_cast
  calc
    _ = 64*((y:ℝ)^3)^2 := by ring
    _ ≤ (N:ℝ)^(0.97:ℝ)*(N:ℝ)^2 :=
      mul_le_mul cmp (pow_le_pow_left₀ (by positivity) cast 2) (by positivity) (by positivity)
    _ = _ := by
      rw [← rpow_mul_natCast np.le,show (0.99:ℝ)*↑(3:ℕ) = 0.97+↑(2:ℕ) by norm_num,
        rpow_add np,rpow_natCast]

theorem neighbor_dvd (s : Scale (log N) u) (big : 4 ≤ y) (top : y^3 ≤ N)
    (adj : n = y^3-1 ∨ n = y^3+1) : n ∣ Q N := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr ?_
  intro q e hq dv
  have le := Cubics.cube_neighbours hq big (adj.imp
    (fun eq => eq ▸ dv) (fun eq => eq ▸ dv))
  exact divide_Q (pow_pos hq.pos e) ((Nat.cast_le.mpr le).trans (cubic_size s top))

structure Center (N p j : ℕ) (u : ℝ) (k : ℕ) : Prop where
  positive : 0 < k
  unit : ¬ p ∣ k
  small : k ∣ Q N
  interior : lo N u < p^(j+3)*k ∧ p^(j+3)*k < N
  even : 2 ∣ p^(j+3)*k
  left : p^(j+3)*k-1 ∣ Q N
  right : p^(j+3)*k+1 ∣ Q N

theorem Block.center (h : Block N p j) (s : Scale (log N) u) {r : ℕ}
    (good : Root p (offset N p j) r) : Center N p j u (r^3) := by
  have big := h.four good
  have pos : 0 < r := by omega
  have place := h.place s good
  refine ⟨pow_pos pos _,fun dv => good.2.2.1 (h.prime.dvd_of_dvd_pow dv),
    h.cofactor s good,place,?_,?_,?_⟩
  · rcases good.2.2.2 with rfl | dv
    · exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : j+3 ≠ 0)) _
    · exact dvd_mul_of_dvd_right (dvd_pow dv (by decide : 3 ≠ 0)) _
  all_goals
    obtain ⟨t,ht⟩ := h.triple
    have eq : p^(j+3)*r^3 = (p^t*r)^3 := by rw [ht,Nat.mul_comm 3,pow_mul,mul_pow]
    have four : 4 ≤ p^t*r := big.trans (Nat.le_mul_of_pos_left _ (pow_pos h.prime.pos _))
    have bound := (eq ▸ place.2 : (p^t*r)^3 < N)
    rw [eq]
    apply neighbor_dvd s four bound.le
    simp

end Gap287.G23.EvenPower
end
