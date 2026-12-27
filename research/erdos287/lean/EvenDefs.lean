import LevelMultiplier

/-! A grid with enough room for successive blocks of three digits.
The low cutoff is N^0.99. All exponents beyond it are multiples of three. -/

noncomputable section
namespace Gap287.G23.EvenPower
open Finset Five LevelClear Real
open scoped Classical

def Q (N : ℕ) := Nat.lcmUpto ⌊(N:ℝ)^(0.99:ℝ)⌋₊
def E (N p : ℕ) := 3*((Nat.log p N-15)/3)
def D (N : ℕ) := Nat.lcm (Q N) (∏ p ∈ N.primesLE, p^E N p)

structure Stack (N M : ℕ) : Prop where
  pos : 0 < M
  base : Q N ∣ M
  blocks : ∀ p : ℕ, p.Prime → (Q N).factorization p < M.factorization p →
    3 ∣ M.factorization p ∧ M.factorization p + 15 ≤ Nat.log p N

variable {N M p j : ℕ} {u : ℝ}

theorem qpos (N : ℕ) : 0 < Q N := Nat.lcmUpto_pos _

theorem extra_pos (N : ℕ) : 0 < ∏ p ∈ N.primesLE, p^E N p :=
  prod_pos fun _ hp => pow_pos (Nat.mem_primesLE.mp hp).2.pos _

theorem dpos (N : ℕ) : 0 < D N := Nat.lcm_pos (qpos N) (extra_pos N)

theorem base (N : ℕ) : Q N ∣ D N := Nat.dvd_lcm_left _ _

theorem valuation (hp : p.Prime) :
    (D N).factorization p = max ((Q N).factorization p) (E N p) := by
  have nz : ∀ q ∈ N.primesLE, q^E N q ≠ 0 :=
    fun q hq => (pow_pos (Nat.mem_primesLE.mp hq).2.pos (E N q)).ne'
  rw [D,Nat.factorization_lcm (qpos N).ne' (extra_pos N).ne',
    Finsupp.sup_apply,Nat.factorization_prod_apply nz]
  have disj : ∀ q ∈ N.primesLE, q ≠ p → (q^E N q).factorization p = 0 := by
    intro q hq ne
    simp [Nat.factorization_pow,(Nat.mem_primesLE.mp hq).2.factorization,Ne.symm ne]
  by_cases low : p ≤ N
  · rw [sum_eq_single_of_mem p (Nat.mem_primesLE.mpr ⟨low,hp⟩) disj,
      Nat.factorization_pow_self hp]
  · have bad : p ∉ N.primesLE := fun m => low (Nat.mem_primesLE.mp m).1
    rw [sum_eq_zero (fun q hq => disj q hq (fun eq => bad (eq ▸ hq)))]
    simp [E,Nat.log_of_lt (lt_of_not_ge low)]

theorem top (N : ℕ) : Stack N (D N) := by
  refine ⟨dpos N,base N,fun p hp lt => ?_⟩
  rw [valuation hp] at lt ⊢
  rw [max_eq_right (by omega : (Q N).factorization p ≤ E N p)]
  unfold E at *
  exact ⟨Nat.dvd_mul_right _ _,by omega⟩

theorem contains (s : Scale (log N) u) : small N ∣ Q N := by
  have np : (1:ℝ) ≤ N := le_trans (by norm_num) (basic_basis s).N_big
  have cmp : ⌊(N:ℝ)^(0.667:ℝ)⌋₊ ≤ ⌊(N:ℝ)^(0.99:ℝ)⌋₊ :=
    Nat.floor_mono (rpow_le_rpow_of_exponent_le np (by norm_num))
  unfold small Nat.lcmUpto
  refine Finset.lcm_dvd fun n hn => ?_
  obtain ⟨pos,hi⟩ := mem_Icc.mp hn
  exact divides_upto pos (hi.trans cmp)

theorem basis (s : Scale (log N) u) : Basis N (D N) u := by
  refine ⟨s,dpos N,(contains s).trans (base N),fun p hp => ?_⟩
  rw [valuation hp]
  unfold E
  omega

theorem divide_Q (pos : 0 < j) (le : (j:ℝ) ≤ (N:ℝ)^(0.99:ℝ)) : j ∣ Q N :=
  divides_upto pos (Nat.le_floor le)

end Gap287.G23.EvenPower
end
