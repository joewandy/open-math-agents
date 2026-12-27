import Powers

/-! On the original, unsquared progression a prime can mark at most
one signed site over the entire path family when d ≥ 2A. Powers
are compared by taking their smaller exponent. -/

namespace Gap287.G23.Signs

def neighbor (z : ℕ) (s : Bool) := if s then z+1 else z-1

structure Visit (N d m t i : ℕ) : Prop where
  window : Window N d m t
  cong : d*t ≡ 2 [MOD period m]
  low : 20*m ≤ i
  high : i < 22*m

def Hit (A : ℝ) (N d t i : ℕ) (s : Bool) (p : ℕ) : Prop :=
  ∃ e : ℕ, (N:ℝ) < A*((p^e:ℕ):ℝ) ∧ p^e ∣ neighbor (d*i*t) s

variable {A : ℝ} {N d m t i j u R p x y : ℕ} {s s' : Bool}

theorem hit_unit (pos : 0 < d*x) (hit : R ∣ neighbor (d*x) s) : d.Coprime R := by
  apply Nat.Coprime.of_dvd_left (Nat.dvd_mul_right d x)
  apply Nat.Coprime.of_dvd_right hit
  cases s with
  | true => exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  | false =>
    have h := (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (d*x-1))).symm
    rw [Nat.sub_add_cancel pos] at h
    exact h

theorem opposite (px : 0 < d*x) (small : x+y < R)
    (minus : R ∣ d*x-1) (plus : R ∣ d*y+1) : False := by
  have cop := hit_unit (s := false) px minus
  have dv : R ∣ d*(x+y) := by
    rw [Nat.mul_add,show d*x+d*y = (d*x-1)+(d*y+1) by omega]
    exact Nat.dvd_add minus plus
  have pos := Nat.pos_of_mul_pos_left px
  exact (not_le.mpr small) (Nat.le_of_dvd (by omega) (cop.symm.dvd_of_dvd_mul_left dv))

theorem local_unique (px : 0 < d*x) (py : 0 < d*y) (small : x+y < R)
    (hx : R ∣ neighbor (d*x) s) (hy : R ∣ neighbor (d*y) s') :
    x = y ∧ s = s' := by
  have cop := hit_unit px hx
  have same (h : d*x ≡ d*y [MOD R]) : x = y :=
    (Nat.ModEq.cancel_left_of_coprime cop.symm h).eq_of_lt_of_lt (by omega) (by omega)
  have eq := (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm
  cases s <;> cases s' <;> simp only [neighbor, Bool.false_eq_true, if_false, if_true] at hx hy eq
  · have he := eq.add_right 1
    rw [Nat.sub_add_cancel px,Nat.sub_add_cancel py] at he
    exact ⟨same he,rfl⟩
  · exact (opposite px small hx hy).elim
  · exact (opposite py (by omega) hy hx).elim
  · exact ⟨same (eq.add_right_cancel' 1),rfl⟩

theorem Visit.high_center (v : Visit N d m t i) : High N (d*(i*t)) := by
  rw [← Nat.mul_assoc]
  exact v.window.high v.low v.high

theorem Visit.decode (v : Visit N d m t i) (w : Visit N d m u j)
    (large : 67 ≤ N) (eq : i*t = j*u) : t = u ∧ i = j := by
  have mod : 44*m ∣ period m := period_dvd (by have := v.high; omega) le_rfl
  have hi : d*(i*t) ≡ 2*i [MOD 44*m] := by
    rw [show d*(i*t) = i*(d*t) by ring,Nat.mul_comm 2 i]
    exact (v.cong.of_dvd mod).mul_left i
  have hj : d*(j*u) ≡ 2*j [MOD 44*m] := by
    rw [show d*(j*u) = j*(d*u) by ring,Nat.mul_comm 2 j]
    exact (w.cong.of_dvd mod).mul_left j
  rw [eq] at hi
  have le := v.high
  have lt := w.high
  have ix : 2*i = 2*j := (hi.symm.trans hj).eq_of_lt_of_lt (by omega) (by omega)
  have ij : i = j := by omega
  rw [← ij] at eq
  have ip := Nat.pos_of_mul_pos_right
    (Nat.pos_of_mul_pos_left (v.high_center.positive large))
  exact ⟨Nat.eq_of_mul_eq_mul_left ip eq,ij⟩

theorem Visit.short_sum (v : Visit N d m t i) (w : Visit N d m u j)
    (room : 2*A ≤ d) (big : N < A*R) : i*t+j*u < R := by
  have h : d*(i*t+j*u) ≤ 2*N := by
    rw [Nat.mul_add]
    have p := v.high_center.2
    have q := w.high_center.2
    omega
  have b : (d:ℝ)*(i*t+j*u:ℕ) ≤ 2*N := by exact_mod_cast h
  by_contra! neg
  have c := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr neg) (Nat.cast_nonneg (α := ℝ) d)
  have f := mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α := ℝ) R)
  linarith only [b,c,f,big]

theorem Visit.unique (v : Visit N d m t i) (w : Visit N d m u j)
    (large : 67 ≤ N) (room : 2*A ≤ d)
    (hp : Hit A N d t i s p) (hq : Hit A N d u j s' p) :
    t = u ∧ i = j ∧ s = s' := by
  obtain ⟨a,top,ha⟩ := hp
  obtain ⟨b,bot,hb⟩ := hq
  rw [Nat.mul_assoc] at ha hb
  have big : (N:ℝ) < A*((p^(min a b):ℕ):ℝ) := by
    rcases le_total a b with h|h
    · rw [min_eq_left h]; exact top
    · rw [min_eq_right h]; exact bot
  obtain ⟨eq,sign⟩ := local_unique (v.high_center.positive large)
    (w.high_center.positive large) (v.short_sum w room big)
    ((Nat.pow_dvd_pow p (min_le_left a b)).trans ha)
    ((Nat.pow_dvd_pow p (min_le_right a b)).trans hb)
  obtain ⟨ht,hi⟩ := v.decode w large eq
  exact ⟨ht,hi,sign⟩

#print axioms hit_unit
#print axioms opposite
#print axioms local_unique
#print axioms Visit.high_center
#print axioms Visit.decode
#print axioms Visit.short_sum
#print axioms Visit.unique
end Gap287.G23.Signs
