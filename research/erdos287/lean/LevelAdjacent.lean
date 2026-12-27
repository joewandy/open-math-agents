import LevelApplication

/-! Record both prime powers and their actual positive cofactors.
The prime bases on consecutive integers are necessarily different. -/

noncomputable section
namespace Gap287.G23.LevelClear
open Finset Five Real
open scoped Classical

variable {N D n p : ℕ} {u : ℝ}

def Witness (N D : ℕ) (u : ℝ) (n p : ℕ) :=
  p.Prime ∧ ∃ e c : ℕ, active N D p (e+1) ∧ n = p^(e+1)*c ∧
    0 < c ∧ (c:ℝ) < cutoff (log N) u ∧ N / cutoff (log N) u < ((p^(e+1):ℕ):ℝ)

theorem Witness.divides (w : Witness N D u n p) : p ∣ n := by
  obtain ⟨_,e,c,_,eq,_⟩ := w
  exact eq.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero e)) c

theorem witness (b : Basis N D u) (s : short N D u n) : ∃ p, Witness N D u n p := by
  obtain ⟨low,high,p,e,⟨hp,act,big⟩,c,eq⟩ := s
  have pos := b.lo_pos.trans_le low
  have cut : (c:ℝ) < cutoff (log N) u := by
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (p^(e+1)))
    have le : (c:ℝ)*((p^(e+1):ℕ):ℝ) ≤ N := by
      rw [mul_comm,← Nat.cast_mul,← eq]
      exact Nat.cast_le.mpr high
    exact le.trans_lt big
  exact ⟨p,hp,e,c,act,eq,Nat.pos_of_mul_pos_left (eq ▸ pos : 0 < p^(e+1)*c),cut,
    (div_lt_iff₀ b.cp).mpr (by rwa [mul_comm])⟩

theorem neighbors (b : Basis N D u) (blocked : ¬ ∃ S, cover N D u S) :
    ∃ n p r : ℕ, lo N u ≤ n ∧ n+1 ≤ N ∧ p ≠ r ∧
      Witness N D u n p ∧ Witness N D u (n+1) r := by
  obtain ⟨n,hn,hn'⟩ := necessary_pair b blocked
  obtain ⟨p,hp⟩ := witness b hn
  obtain ⟨r,hr⟩ := witness b hn'
  refine ⟨n,p,r,hn.1,hn'.2.1,?_,hp,hr⟩
  intro eq
  subst r
  exact hp.1.not_dvd_one ((Nat.dvd_add_iff_right hp.divides).mpr hr.divides)

theorem basic_neighbors (s : Scale (log N) u) (blocked : ¬ ∃ S, cover N (basic N) u S) :
    ∃ n p r : ℕ, lo N u ≤ n ∧ n+1 ≤ N ∧ p ≠ r ∧
      Witness N (basic N) u n p ∧ Witness N (basic N) u (n+1) r :=
  neighbors (basic_basis s) blocked

end Gap287.G23.LevelClear
end
