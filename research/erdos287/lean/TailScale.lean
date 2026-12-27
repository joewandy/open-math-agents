import TailSum

/-! The powers chosen for the even reserve satisfy all the numerical requirements. -/
noncomputable section
namespace Gap287.G23.Tail

open Finset Real
open scoped Classical
variable {N T : ℕ} {H : ℝ} {A J : Finset ℕ}

theorem Frame.enough (s : Frame N T H A J) (b : Size N T H) (two : 2 ≤ T) :
    8 ≤ #A := by
  have jne : J.Nonempty := by
    by_contra h
    have p := s.product
    rw [not_nonempty_iff_eq_empty.mp h, prod_empty] at p
    have := b.hn
    omega
  obtain ⟨j, hj⟩ := jne
  obtain ⟨D, many, rows⟩ := s.rows 2 (Nat.mem_primesLE.mpr ⟨two, Nat.prime_two⟩)
  have hp : 0 < H := by linarith [b.hp]
  have paid : (#D:ℝ) ≤ (#A:ℝ)*(2*H) := by
    apply price (N := N) hp
    intro d hd
    obtain ⟨_, hi, row⟩ := rows d hd
    obtain ⟨n, ha, dv, _⟩ := row j hj
    exact ⟨n, ha, dv, (s.sizes n ha).1, (s.sizes n ha).2, hi⟩
  have high : 16 ≤ H^5 := (show 16 ≤ H by linarith [b.hp]).trans
    (le_self_pow₀ (by linarith [b.hp]) (by decide))
  have large : (8:ℝ) ≤ #A := by
    apply le_of_mul_le_mul_right _ (show 0 < 2*H by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right high hp.le, many, paid]
  exact_mod_cast large

theorem numerics (big : 10^18 ≤ log N) :
    Size N ⌊(N:ℝ)^(0.99:ℝ)⌋₊ ((N:ℝ)^(0.001:ℝ)) ∧ 2 ≤ ⌊(N:ℝ)^(0.99:ℝ)⌋₊ := by
  have pos : 0 < N := Nat.pos_of_ne_zero (by intro h; norm_num [h] at big)
  have np : 0 < (N:ℝ) := by positivity
  have bn : (100:ℝ) ≤ N := by linarith [log_le_sub_one_of_pos np]
  have hn : 100 ≤ N := by exact_mod_cast bn
  have mt : 2 ≤ ⌊(N:ℝ)^(0.99:ℝ)⌋₊ := by
    apply Nat.le_floor
    rw [Real.rpow_def_of_pos np]
    push_cast
    linarith [Real.add_one_le_exp (log N*0.99)]
  have cap : ⌊(N:ℝ)^(0.99:ℝ)⌋₊ ≤ N := by
    apply Nat.floor_le_of_le
    exact Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
  let H := (N:ℝ)^(0.001:ℝ)
  have bound : 640*log N ≤ H := by
    unfold H
    rw [Real.rpow_def_of_pos np, show log (N:ℝ)*0.001 = log N/2000+log N/2000 by ring, Real.exp_add]
    have a := Real.add_one_le_exp (log N / 2000)
    have a' : (0:ℝ) ≤ log N := by linarith
    have d : 1280000 ≤ exp (log N / 2000) := by linarith
    have e := mul_le_mul (show log N/2000 ≤ exp (log N/2000) by linarith) d
      (by norm_num) (Real.exp_pos _).le
    linarith
  have b : 100 ≤ H := by linarith
  exact ⟨⟨hn, by omega, cap, b, by change 2*log N ≤ H; linarith, bound.trans (by change H ≤ H^2; nlinarith)⟩, mt⟩

#print axioms Frame.enough
#print axioms numerics
end Gap287.G23.Tail
end
