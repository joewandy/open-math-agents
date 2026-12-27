import ReserveFactors

/-! Two coprime divisors above A suffice on either neighbor. -/

namespace Gap287.G23.Reserve

variable {A : ℝ} {p N n z x y : ℕ}

def Clear (N : ℕ) (A : ℝ) (n : ℕ) : Prop :=
  ∀ z : ℕ, z+1=n ∨ n+1=z → ∀ p e : ℕ, Nat.Prime p → p^e ∣ z →
    A*((p^e:ℕ):ℝ) ≤ N

theorem protect (nz : 0 < z) (le : z ≤ N)
    (lo : A < x) (hi : A < y) (cop : x.Coprime y) (dv : x*y ∣ z)
    (r e : ℕ) (pr : r.Prime) (h : r^e ∣ z) :
    A*((r^e:ℕ):ℝ) ≤ N := by
  have pick (t : ℕ) (large : A < t) (div : t ∣ z) (free : r.Coprime t) :
      A*((r^e:ℕ):ℝ) ≤ N := by
    have prod : t*r^e ∣ z := (free.symm.pow_right e).mul_dvd_of_dvd_of_dvd div h
    exact (mul_le_mul_of_nonneg_right large.le (Nat.cast_nonneg _)).trans
      (by exact_mod_cast (Nat.le_of_dvd nz prod).trans le)
  by_cases bad : r ∣ x
  · exact pick y hi ((dvd_mul_left y x).trans dv) (cop.of_dvd_left bad)
  exact pick x lo ((dvd_mul_right x y).trans dv) (pr.coprime_iff_not_dvd.mpr bad)

namespace Gates
variable (g : Gates p A)

def period := g.a*g.b*(g.c*g.d)

theorem main (lo : 2 ≤ A) : 1 < g.period ∧ 0 < g.c*g.d := by
  obtain ⟨l,r,s,t⟩ := g.low
  have a : 2 < g.a := by exact_mod_cast lo.trans_lt l
  have b : 2 < g.b := by exact_mod_cast lo.trans_lt r
  have c : 2 < g.c := by exact_mod_cast lo.trans_lt s
  have d : 2 < g.d := by exact_mod_cast lo.trans_lt t
  have cp : 0 < g.c*g.d := by positivity
  exact ⟨lt_of_lt_of_le (by omega : 1 < g.a)
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < g.b)).trans
      (Nat.le_mul_of_pos_right _ cp)),cp⟩

theorem residue (lo : 2 ≤ A) : ∃ t : ℕ, ∀ n N : ℕ,
    1 < n → n < N → n ≡ t [MOD g.period] → Clear N A n := by
  obtain ⟨t,left,right⟩ := Nat.chineseRemainder g.cop 1 (g.c*g.d-1)
  refine ⟨t,fun n N pos le eq z side => ?_⟩
  rcases side with h|h
  · have l : z+1 ≡ 0+1 [MOD g.a*g.b] := by
      rw [h,zero_add]
      exact (eq.of_mul_right _).trans left
    exact protect (by omega) (by omega) g.low.1 g.low.2.1 g.one
      (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' _ l))
  · have r := ((eq.of_mul_left _).trans right).add_right 1
    rw [h,Nat.sub_add_cancel (g.main lo).2] at r
    exact protect (by omega) (by omega) g.low.2.2.1 g.low.2.2.2 g.two
      ((r.dvd_iff dvd_rfl).mpr dvd_rfl)

#print axioms main
#print axioms residue
end Gates
#print axioms protect
end Gap287.G23.Reserve
