import StallProgression

/-! Positive integral multiples of powers, with either unit offset. -/
namespace Gap287.G23.Stall
open Finset

def side : Bool → ℕ → ℕ
  | false, n => n-1
  | true, n => n+1

def neighbours (K G : ℕ) : Finset (ℕ × ℕ × Bool) :=
  Icc 1 K ×ˢ Icc 1 G ×ˢ univ

def numerator (i : ℕ × ℕ × Bool) (t : ℕ) : ℕ :=
  side i.2.2 (i.1*t^i.2.1)

variable {a b t g p q m n M K G : ℕ} {s : Bool}

theorem mem_neighbours : (a,g,s) ∈ neighbours K G ↔
    (1 ≤ a ∧ a ≤ K) ∧ (1 ≤ g ∧ g ≤ G) := by
  simp [neighbours]

theorem side_pos (s : Bool) (hm : 1 < m) : 0 < side s m := by
  cases s <;> simp only [side] <;> omega

theorem side_coprime (s : Bool) (hm : 1 < m) : m.Coprime (side s m) := by
  cases s with
  | false => exact (Nat.coprime_self_sub_right hm.le).mpr (Nat.coprime_one_right _)
  | true => exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

theorem side_strict (s : Bool) (hm : 1 < m) (lt : m < n) : side s m < side s n := by
  cases s <;> simp only [side] <;> omega

theorem side_congr (s : Bool) (hm : 1 < m) (hn : 1 < n) (congr : m ≡ n [MOD M]) :
    side s m ≡ side s n [MOD M] := by
  cases s with
  | false => exact Nat.ModEq.sub_right hm.le hn.le congr
  | true => exact congr.add_right _

theorem power_large (ha : 1 ≤ a) (hg : 1 ≤ g) (ht : 1 < t) : 1 < a*t^g :=
  (ht.trans_le (Nat.le_self_pow (by omega : g ≠ 0) _)).trans_le (Nat.le_mul_of_pos_left _ ha)

theorem neighbours_family (K G : ℕ) : Family (neighbours K G) numerator := by
  constructor
  · rintro ⟨a,g,s⟩ hi t ht
    obtain ⟨⟨ha,_⟩,hg,_⟩ := mem_neighbours.mp hi
    exact side_pos s (power_large ha hg ht)
  · rintro ⟨a,g,s⟩ hi t ht
    obtain ⟨⟨ha,_⟩,hg,_⟩ := mem_neighbours.mp hi
    exact Nat.Coprime.of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self t (by omega : g ≠ 0)) a)
      (side_coprime s (power_large ha hg ht))
  · rintro ⟨a,g,s⟩ hi t p ht lt
    obtain ⟨⟨ha,_⟩,hg,_⟩ := mem_neighbours.mp hi
    exact side_strict s (power_large ha hg ht)
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left lt (by omega : g ≠ 0)) ha)
  · rintro ⟨a,g,s⟩ hi t p M ht hp congr
    obtain ⟨⟨ha,_⟩,hg,_⟩ := mem_neighbours.mp hi
    exact side_congr s (power_large ha hg ht) (power_large ha hg hp)
      ((congr.pow g).mul_left a)

theorem sign_of_gap {z : ℤ} (hm : 1 < m)
    (gap : |(m:ℤ) - (b:ℤ)*z| = 1) : ∃ s, side s m = b*z.natAbs := by
  have eq := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp gap
  have mag : ((b*z.natAbs:ℕ):ℤ) = (b:ℤ)*z := by
    have nonneg : 0 ≤ (b:ℤ)*z := by omega
    simpa [Int.natAbs_mul] using Int.natAbs_of_nonneg nonneg
  rcases eq with h|h
  · exact ⟨false,by rw [side]; omega⟩
  · exact ⟨true,by rw [side]; omega⟩

#print axioms mem_neighbours
#print axioms side_pos
#print axioms side_coprime
#print axioms side_strict
#print axioms side_congr
#print axioms power_large
#print axioms neighbours_family
#print axioms sign_of_gap
end Gap287.G23.Stall
