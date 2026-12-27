import LocalPower
import LocalRows

/-!
A fixed adjacent pair yields the independent conclusion for every admissible
left endpoint. Adjacent multiples of two prime powers supply such pairs
throughout an interval, with either orientation.
-/

section
namespace Gap287.G23.LocalRange

open Finset

def Fixed (M : ℕ) : Prop :=
  ∃ x : ℕ, x + 1 ≤ M ∧ (∑ n ∈ Finset.Ioc x M, 1 / (n : ℝ)) < 1 ∧
    ∀ y : ℕ, (y = x ∨ y = x + 1) → LocalPower.Excluded M y

def Range (l u : ℕ) : Prop := ∀ M, l ≤ M → M ≤ u → Fixed M

theorem Range.join {a b c d : ℕ} (left : Range a b) (right : Range c d)
    (link : c ≤ b+1) : Range a d := by
  intro M hM hm
  by_cases h : M ≤ b
  · exact left M hM h
  · exact right M (by omega) hm

theorem canonical {M y : ℕ} (ban : LocalPower.Excluded M y) :
    ∃ p : ℕ, Canonical M y p := by
  obtain ⟨p, E, hp, py, _, all, _, bad⟩ := ban
  refine ⟨p, hp, py, ?_⟩
  intro W sub div test hit
  exact bad W sub div hit (transfer sub all test)

theorem Fixed.independent {M A : ℕ} (f : Fixed M) (lo : 2 ≤ A)
    (mass : 1 ≤ ∑ n ∈ Icc A M, 1 / (n : ℝ)) : Independent A M := by
  obtain ⟨x, right, short, blocked⟩ := f
  have left : A ≤ x := by
    by_contra! above
    have sub : Icc A M ⊆ Ioc x M := fun n hn => mem_Ioc.mpr
      ⟨above.trans_le (mem_Icc.mp hn).1, (mem_Icc.mp hn).2⟩
    exact short.not_ge (mass.trans
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)))
  obtain ⟨p, u⟩ := canonical (blocked x (.inl rfl))
  obtain ⟨q, v⟩ := canonical (blocked (x+1) (.inr rfl))
  exact combine lo left right u v

theorem Range.independent {l u A M : ℕ} (band : Range l u)
    (lo : l ≤ M) (hi : M ≤ u) (first : 2 ≤ A)
    (mass : 1 ≤ ∑ n ∈ Icc A M, 1 / (n : ℝ)) : Independent A M :=
  (band M lo hi).independent first mass

/-- The two rows can use different powers, caps and clearing multipliers. -/
theorem interval_powers {p q a b z U K D L E g f : ℕ}
    (cap : RenewRow.Cap K D) (cap' : RenewRow.Cap L E)
    (hp : p.Prime) (hq : q.Prime) (hg : 0 < g) (hf : 0 < f)
    (lp : K*D < p) (lq : L*E < q)
    (pair : (a*p^g=z ∧ b*q^f=z+1) ∨ (a*p^g=z+1 ∧ b*q^f=z))
    (lo : 2 ≤ z) (hi : U ≤ 2718*z/1000)
    (cp : U < (K+1)*p^g) (cq : U < (L+1)*q^f) : Range (z+1) U := by
  intro M low high
  have left : LocalPower.Excluded M (a*p^g) :=
    LocalPower.top cap hp hg lp (high.trans_lt cp) (dvd_mul_left ..)
  have right : LocalPower.Excluded M (b*q^f) :=
    LocalPower.top cap' hq hf lq (high.trans_lt cq) (dvd_mul_left ..)
  refine ⟨z, low, harmonic (by omega) (by omega) (high.trans hi), ?_⟩
  intro y hy
  rcases pair with ⟨u,v⟩ | ⟨u,v⟩ <;> rw [u] at left <;> rw [v] at right
  · rcases hy with rfl | rfl
    · exact left
    · exact right
  · rcases hy with rfl | rfl
    · exact right
    · exact left

/-- Consecutive multiples of a prime square and a prime, in either order. -/
theorem interval {p q a b z U K D : ℕ} (cap : RenewRow.Cap K D)
    (hp : p.Prime) (hq : q.Prime) (lp : K*D < p) (lq : K*D < q)
    (pair : (a*p^2=z ∧ b*q=z+1) ∨ (a*p^2=z+1 ∧ b*q=z))
    (lo : 2 ≤ z) (hi : U ≤ 2718*z/1000)
    (cp : U < (K+1)*p^2) (cq : U < (K+1)*q) : Range (z+1) U :=
  interval_powers (a := a) (b := b) (g := 2) (f := 1)
    cap cap hp hq (by decide) (by decide) lp lq
    (by simpa only [pow_one] using pair) lo hi cp (by simpa only [pow_one] using cq)

#print axioms Range.join
#print axioms canonical
#print axioms Fixed.independent
#print axioms Range.independent
#print axioms interval_powers
#print axioms interval
end Gap287.G23.LocalRange
end
