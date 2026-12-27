import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Prime powers on the neighbours of a cube or a fourfold fourth power. -/

namespace Gap287.G23.Cubics

variable {p a b y e : ℕ}

/-- Removing the gcd from each factor leaves two coprime factors.
The entire prime power then divides one original factor times the gcd. -/
theorem product_bound (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hd : p^e ∣ a*b) :
    p^e ≤ a.gcd b * a ∨ p^e ≤ a.gcd b * b := by
  have gpos := Nat.gcd_pos_of_pos_left b ha
  have co := Nat.coprime_div_gcd_div_gcd gpos
  have ea := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have eb := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  by_cases h : p ∣ a / a.gcd b
  · have h' : ¬p ∣ b / a.gcd b := by
      intro h'
      have hu := Nat.dvd_gcd h h'
      rw [co.gcd_eq_one] at hu
      exact hp.not_dvd_one hu
    left
    apply Nat.le_of_dvd (Nat.mul_pos gpos ha)
    apply ((hp.coprime_iff_not_dvd.mpr h').pow_left e).dvd_of_dvd_mul_right
    rw [mul_comm (a.gcd b) a, mul_assoc, eb]
    exact hd
  · right
    apply Nat.le_of_dvd (Nat.mul_pos gpos hb)
    apply ((hp.coprime_iff_not_dvd.mpr h).pow_left e).dvd_of_dvd_mul_left
    rw [← mul_assoc, mul_comm (a / a.gcd b), ea]
    exact hd

private theorem small_gcd (a b : ℕ) : a.gcd (a*b+3) ≤ 3 := by
  let g := a.gcd (a*b+3)
  have div : g ∣ a*b := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  exact Nat.le_of_dvd (by decide) ((Nat.dvd_add_iff_right div).mpr (Nat.gcd_dvd_right _ _))

private theorem cubic_bound {a b : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hd : p^e ∣ a * (a*b+3)) (h₁ : 3*a ≤ 4*y^2) (h₂ : 3*(a*b+3) ≤ 4*y^2) :
    p^e ≤ 4*y^2 := by
  rcases product_bound hp ha (by omega) hd with h | h
  · exact h.trans ((Nat.mul_le_mul_right _ (small_gcd _ _)).trans h₁)
  · exact h.trans ((Nat.mul_le_mul_right _ (small_gcd _ _)).trans h₂)

/-- Both signs, including powers of three that may meet both factors. -/
theorem cube_neighbours (hp : p.Prime) (hy : 4 ≤ y)
    (hd : p^e ∣ y^3-1 ∨ p^e ∣ y^3+1) : p^e ≤ 4*y^2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hy
  rcases hd with h | h
  · have eq : (4+t)^3 = (3+t)*((3+t)*(6+t)+3)+1 := by ring
    rw [eq,Nat.add_sub_cancel] at h
    exact cubic_bound hp (by omega) h (by nlinarith) (by nlinarith)
  · have eq : (4+t)^3+1 = (5+t)*((5+t)*(2+t)+3) := by ring
    rw [eq] at h
    exact cubic_bound hp (by omega) h (by nlinarith) (by nlinarith)

private theorem quartic_bound (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hd : p^e ∣ a*b) (hg : a.gcd b ∣ 1)
    (h₁ : a ≤ 5*y^2) (h₂ : b ≤ 5*y^2) : p^e ≤ 5*y^2 := by
  have eq := Nat.eq_one_of_dvd_one hg
  rcases product_bound hp ha hb hd with h | h
  · rw [eq,one_mul] at h
    exact h.trans h₁
  · rw [eq,one_mul] at h
    exact h.trans h₂

private theorem quartic_plus_aux (t : ℕ) :
    (2*(1+t)*t+1).gcd (2*(1+t)^2+2*(1+t)+1) ∣ 1 := by
  let a := 2*(1+t)*t+1
  let b := 2*(1+t)^2+2*(1+t)+1
  have e : t*b + 2 = (2+t)*a := by dsimp [a,b]; ring
  have hg : a.gcd b ∣ 2 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_right a b) t)).mpr
    rw [e]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have h : a.gcd b ∣ 2*(1+t)*t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hg _) _
  exact (Nat.dvd_add_iff_right h).mpr (Nat.gcd_dvd_left a b)

theorem quartic_neighbours (hp : p.Prime) (hy : 1 ≤ y)
    (hd : p^e ∣ 4*y^4-1 ∨ p^e ∣ 4*y^4+1) : p^e ≤ 5*y^2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hy
  rcases hd with h | h
  · let a := 2*t^2+4*t+1
    let b := 2*(1+t)^2+1
    have e : 4*(1+t)^4 = a*b+1 := by dsimp [a,b]; ring
    rw [e,Nat.add_sub_cancel] at h
    have hg : a.gcd b ∣ 1 := by
      have e' : a*((1+t)^2+1)+1 = b*(1+t)^2 := by dsimp [a,b]; ring
      apply (Nat.dvd_add_iff_right
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) ((1+t)^2+1))).mpr
      rw [e']
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) _
    exact quartic_bound hp (by dsimp [a]; omega) (by dsimp [b]; omega) h hg
      (by dsimp [a]; nlinarith) (by dsimp [b]; nlinarith)
  · have e : 4*(1+t)^4+1 = (2*(1+t)*t+1)*(2*(1+t)^2+2*(1+t)+1) := by ring
    rw [e] at h
    exact quartic_bound hp (by omega) (by omega) h (quartic_plus_aux t)
      (by nlinarith) (by nlinarith)

#print axioms product_bound
#print axioms cube_neighbours
#print axioms quartic_neighbours
end Gap287.G23.Cubics
