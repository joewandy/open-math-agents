import G29Prime
import G29Band

namespace Gap287.G29
open Finset

set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

def R := 29*1066001^849-1
def height (z : ℕ) := 2^(2^(4096*(145*2^z)^10))
def Scale (n : ℕ) := n = 19937 ∨ n = 21701 ∨ n = 23209 ∨ n = 44497
def Band (n M : ℕ) := 2^n ≤ M ∧ 1000000000*M ≤ 2718281828*2^n
def Region (M : ℕ) := (6170*d < M ∧ M < 14561*d) ∨ (∃ n, Scale n ∧ Band n M)

theorem placement : R < 6170*d ∧ 6170*d < 12196*d ∧ 12220*d < 14561*d ∧
    14561*d < 2^19937 ∧ 3*2^19937 < 2^21701 ∧ 3*2^21701 < 2^23209 ∧
    3*2^23209 < 2^44497 ∧ 3*2^44497 < 2^50000 := by decide +kernel

theorem room (z : ℕ) : 2^50000 < height z := by
  have h : 0 < (145 * 2^z:ℕ)^10 := by positivity
  have a : 16 ≤ 4096*(145 * 2^z:ℕ)^10 :=
    le_trans (by decide : 16 ≤ 4096*1) (Nat.mul_le_mul_left 4096 h)
  have b : 50000 < 2^(4096*(145 * 2^z:ℕ)^10) :=
    lt_of_lt_of_le (by decide : 50000 < (2:ℕ)^16) (Nat.pow_le_pow_right (by decide) a)
  exact Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) b

theorem share :
    49409*(12196*d-R-1) < 100000*(6026*d-1) ∧
    100000*(6026*d-1) < 49410*(12196*d-R-1) ∧
    (12196*d-1-6170*d)+(14561*d-1-12220*d) = 8367*d-2 := by decide +kernel

/-- Arithmetic consequence only. Supply the exceptional count from G28 on paper. -/
theorem afterExceptions (E : ℕ) (small : 200*E < 6170*d) :
    49156*(12196*d-R-1) < 100000*(6026*d-1-E) := by
  have a : 49156*(12196*d-R-1) + 500*(6170*d) < 100000*(6026*d-1) := by decide +kernel
  omega

theorem localShare (E : ℕ) (small : 100000*E < 438*(6026*d-1)) :
    4919*(12196*d-R-1) < 10000*(6026*d-1-E) := by
  have a : 49190*(12196*d-R-1) < 99562*(6026*d-1) := by decide +kernel
  omega

theorem margins :
    51*(23360+21)*10^11 + 10*11680*23360 < 438*10^6*11680*23360 ∧
    51*(23360+20001)*10^11 + 10000*11680*23360 < 820*10^6*11680*23360 := by
  decide +kernel

theorem earlyMask : (Nat.factorial 18 / 6 + Nat.factorial 18 / 8 + Nat.factorial 18 / 9 +
    Nat.factorial 18 / 10 + Nat.factorial 18 / 14 + Nat.factorial 18 / 16 +
    Nat.factorial 18 / 17 + Nat.factorial 18 / 18) % 1129 = 0 := by decide +kernel

theorem sites (M : ℕ) (h : Region M) : ∃ z, Hole M z := by
  rcases h with ⟨lo,hi⟩|⟨n,hs,lo,hi⟩
  · exact wide lo hi
  have hp : Nat.Prime (2^n-1) := by
    rcases hs with rfl|rfl|rfl|rfl
    · exact p19937
    · exact p21701
    · exact p23209
    · exact p44497
  have hn : 4 ≤ n := by rcases hs with rfl|rfl|rfl|rfl <;> decide
  exact ⟨_,mersenne_band hn hp lo hi⟩

theorem result {k : ℕ} (hk : 2 ≤ k) (f : Fin k → ℕ)
    (mono : StrictMono f) (init : 1 < f ⟨0, by omega⟩)
    (one : (∑ i, 1 / (f i : ℝ)) = 1)
    (h : Region (f ⟨k-1, by omega⟩)) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ f i + 3 ≤ f j :=
  orderedGap hk f mono init one (sites _ h)

#print axioms placement
#print axioms room
#print axioms share
#print axioms afterExceptions
#print axioms localShare
#print axioms margins
#print axioms earlyMask
#print axioms sites
#print axioms result
end Gap287.G29
