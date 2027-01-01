import Erdos287.DivisorTuples

/-! Reindex ordered pairs by their complete gcd and two coprime factors. -/
noncomputable section
namespace Gap287.G41.Double
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

variable {g D N : ℕ}

theorem sumDividing (N : ℕ) (gp : 0 < g) (f : ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, if g ∣ n then f n else 0) =
      ∑ l ∈ Icc 1 (N/g), f (g*l) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun i _ => g*i)
  · intro i hi
    obtain ⟨ip,iu⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos gp ip,by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le gp).mp iu⟩,dvd_mul_right _ _⟩
  · intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_left gp e
  · intro n hn
    obtain ⟨u,h⟩ := mem_filter.mp hn
    obtain ⟨np,nu⟩ := mem_Icc.mp u
    exact ⟨n/g,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd np h) gp,
      Nat.div_le_div_right nu⟩,Nat.mul_div_cancel' h⟩
  · intro i _
    rfl

theorem gcdBlock (N : ℕ) (gp : 0 < g) (A : ℕ → ℕ → ℂ) :
    (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, if Nat.gcd m n = g then A m n else 0) =
      ∑ l ∈ Icc 1 (N/g), ∑ r ∈ Icc 1 (N/g),
        if l.Coprime r then A (g*l) (g*r) else 0 := by
  let K (m n : ℕ) := if Nat.gcd m n = g then A m n else 0
  have e : (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, K m n) =
      ∑ m ∈ Icc 1 N, if g ∣ m then ∑ n ∈ Icc 1 N, K m n else 0 := by
    apply sum_congr rfl
    intro m _
    split
    · rfl
    rename_i h
    apply sum_eq_zero
    intro n _
    have a : Nat.gcd m n ≠ g := fun z => h (z ▸ Nat.gcd_dvd_left m n)
    unfold K
    rw [ite_eq_right a]
  change (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, K m n) = _
  rw [e,sumDividing N gp]
  apply sum_congr rfl
  intro l _
  have z : (∑ n ∈ Icc 1 N, K (g*l) n) =
      ∑ n ∈ Icc 1 N, if g ∣ n then K (g*l) n else 0 := by
    apply sum_congr rfl
    intro n _
    split
    · rfl
    rename_i h
    have a : Nat.gcd (g*l) n ≠ g := fun d => h (d ▸ Nat.gcd_dvd_right (g*l) n)
    unfold K
    rw [ite_eq_right a]
  rw [z,sumDividing N gp]
  apply sum_congr rfl
  intro r _
  have eq : Nat.gcd (g*l) (g*r) = g ↔ l.Coprime r := by
    rw [Nat.gcd_mul_left]
    constructor
    · intro h
      exact Nat.eq_of_mul_eq_mul_left gp (h.trans (Nat.mul_one g).symm)
    · intro h
      rw [h.gcd_eq_one,mul_one]
  simp only [K,eq]

theorem byGcd (N D : ℕ) (A : ℕ → ℕ → ℂ)
    (drop : ∀ m n, D < Nat.gcd m n → A m n = 0) :
    (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, A m n) =
      ∑ g ∈ Icc 1 D, ∑ l ∈ Icc 1 (N/g), ∑ r ∈ Icc 1 (N/g),
        if l.Coprime r then A (g*l) (g*r) else 0 := by
  have e := sum_congr (rfl : Icc 1 D = Icc 1 D)
    (fun g hg => gcdBlock N (mem_Icc.mp hg).1 A)
  rw [← e]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro n _
  have p := Nat.gcd_pos_of_pos_left n (mem_Icc.mp hm).1
  by_cases h : Nat.gcd m n ≤ D
  · exact (sum_ite_eq_of_mem (Icc 1 D) (Nat.gcd m n) (fun _ => A m n)
      (mem_Icc.mpr ⟨p,h⟩)).symm
  simp [drop _ _ (lt_of_not_ge h)]

#print axioms byGcd
end Gap287.G41.Double
