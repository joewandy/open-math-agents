import EvenDefs

/-! Each step removes a full cubic block unless the required exponent
of Q lies in its interior. The least common multiple gives the proper projection. -/

noncomputable section
namespace Gap287.G23.EvenPower
open Finset Five LevelClear Real
open scoped Classical

def nextGrid (N p j c : ℕ) := Nat.lcm (Q N) (p^j*c)

structure Block (N p j : ℕ) : Prop where
  prime : p.Prime
  triple : 3 ∣ j+3
  high : ¬ p^(j+3) ∣ Q N
  room : p^(j+3+15) ≤ N

variable {N M p j c : ℕ}

theorem Stack.pick (s : Stack N M) (ne : M ≠ Q N) :
    ∃ p j c : ℕ, Block N p j ∧ M = p^(j+3)*c ∧ ¬ p ∣ c := by
  have miss : ¬ M ∣ Q N := fun dv => ne (Nat.dvd_antisymm dv s.base)
  rw [← Nat.factorization_prime_le_iff_dvd s.pos.ne' (qpos N).ne'] at miss
  push Not at miss
  obtain ⟨p,hp,lt⟩ := miss
  obtain ⟨triple,high⟩ := s.blocks p hp lt
  have big : 3 ≤ M.factorization p := Nat.le_of_dvd (by omega) triple
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' big
  obtain ⟨e,c,unit,hc⟩ := Nat.exists_eq_pow_mul_and_not_dvd s.pos.ne' p hp.ne_one
  have enz : c ≠ 0 := by intro eq; rw [eq,mul_zero] at hc; exact s.pos.ne' hc
  have ev : e = M.factorization p := by
    rw [hc,Nat.factorization_mul (pow_pos hp.pos _).ne' enz,Finsupp.add_apply,
      Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd unit,add_zero]
  rw [hj] at lt triple high
  have npos : N ≠ 0 := by intro eq; rw [eq,Nat.log_zero_right] at high; omega
  refine ⟨p,j,c,⟨hp,triple,?_,Nat.pow_le_of_le_log npos high⟩,?_,unit⟩
  · rw [hp.pow_dvd_iff_le_factorization (qpos N).ne']
    exact not_le.mpr lt
  · rwa [← hj,← ev]

theorem Block.lower (h : Block N p j) (unit : ¬p ∣ c) :
    ¬p^(j+3) ∣ nextGrid N p j c := by
  have cn : c ≠ 0 := fun eq => unit (eq.symm ▸ dvd_zero _)
  have pos := Nat.mul_pos (pow_pos h.prime.pos j) (Nat.pos_of_ne_zero cn)
  have high := h.high
  rw [h.prime.pow_dvd_iff_le_factorization (qpos N).ne'] at high
  rw [nextGrid,h.prime.pow_dvd_iff_le_factorization (Nat.lcm_pos (qpos N) pos).ne',
    Nat.factorization_lcm (qpos N).ne' pos.ne',Finsupp.sup_apply,
    Nat.factorization_mul (pow_pos h.prime.pos _).ne' cn,Finsupp.add_apply,
    Nat.factorization_pow_self h.prime,Nat.factorization_eq_zero_of_not_dvd unit]
  omega

theorem Block.smaller (h : Block N p j) (unit : ¬p ∣ c)
    (s : Stack N (p^(j+3)*c)) :
    nextGrid N p j c ∣ p^(j+3)*c ∧ nextGrid N p j c < p^(j+3)*c := by
  have dv : nextGrid N p j c ∣ p^(j+3)*c :=
    Nat.lcm_dvd s.base (mul_dvd_mul (Nat.pow_dvd_pow p (by omega)) dvd_rfl)
  refine ⟨dv,lt_of_le_of_ne (Nat.le_of_dvd s.pos dv) fun eq => h.lower unit ?_⟩
  rw [eq]
  exact Nat.dvd_mul_right _ _

theorem Block.next (h : Block N p j) (unit : ¬p ∣ c)
    (s : Stack N (p^(j+3)*c)) : Stack N (nextGrid N p j c) := by
  have cn : c ≠ 0 := fun eq => unit (eq.symm ▸ dvd_zero _)
  have pos := Nat.mul_pos (pow_pos h.prime.pos j) (Nat.pos_of_ne_zero cn)
  refine ⟨Nat.lcm_pos (qpos N) pos,Nat.dvd_lcm_left _ _,fun r hr lt => ?_⟩
  have eq : (nextGrid N p j c).factorization r = (p^j*c).factorization r := by
    rw [nextGrid,Nat.factorization_lcm (qpos N).ne' pos.ne',Finsupp.sup_apply] at lt ⊢
    exact max_eq_right (by omega)
  rw [eq] at lt ⊢
  by_cases same : p = r
  · subst r
    rw [Nat.factorization_mul (pow_pos h.prime.pos _).ne' cn,Finsupp.add_apply,
      Nat.factorization_pow_self h.prime,Nat.factorization_eq_zero_of_not_dvd unit,add_zero]
    have := h.triple
    have le := Nat.le_log_of_pow_le h.prime.one_lt h.room
    omega
  · have keep : (p^j*c).factorization r = (p^(j+3)*c).factorization r := by
      simp only [Nat.factorization_mul (pow_pos h.prime.pos _).ne' cn,Finsupp.add_apply]
      simp [Nat.factorization_pow,h.prime.factorization,Ne.symm same]
    rw [keep] at lt ⊢
    exact s.blocks r hr lt

end Gap287.G23.EvenPower
end
