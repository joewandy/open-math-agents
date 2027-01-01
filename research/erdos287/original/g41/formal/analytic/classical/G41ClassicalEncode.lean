import G41ClassicalScope
import Mathlib.Data.List.OfFn

/-! Raw lists and fixed coordinate tuples. Mark and late positions
keep their order, and the short word is represented by its product. -/
noncomputable section
namespace Gap287.G41.Slot
open Finset Real Rosser
open scoped Classical
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false

variable {m l : ℕ} {p : Pos m l → ℕ}

def make (q d S : ℕ) (marks : Fin m → ℕ) (tail : Fin l → ℕ) : Pos m l → ℕ
  | .shared => q
  | .extra => d
  | .short => S
  | .mark i => marks i
  | .long i => tail i

theorem make_primes (q d S : ℕ) (x : Fin m → ℕ) (y : Fin l → ℕ) :
    primes (make q d S x y) = List.ofFn x := by
  rw [primes,marks,List.map_ofFn]
  rfl

theorem make_late (q d S : ℕ) (x : Fin m → ℕ) (y : Fin l → ℕ) :
    late (make q d S x y) = List.ofFn y := by
  rw [late,longs,List.map_ofFn]
  rfl

def encode (q d : ℕ) (s t r : List ℕ) : Pos t.length r.length → ℕ :=
  make q d s.prod t.get r.get

theorem encode_primes (q d : ℕ) (s t r : List ℕ) :
    primes (encode q d s t r) = t := by rw [encode,make_primes,List.ofFn_get]

theorem encode_late (q d : ℕ) (s t r : List ℕ) :
    late (encode q d s t r) = r := by rw [encode,make_late,List.ofFn_get]

theorem encode_level (q d : ℕ) (s t r : List ℕ) (V b : ℝ) :
    level V b (encode q d s t r) = b - (Draws.logs V t).sum := by
  change b - ((primes (encode q d s t r)).map lg).sum/V = _
  rw [encode_primes,logs_sum]

theorem encode_request (q d : ℕ) (s t r : List ℕ) (V b z : ℝ)
    (early u adapt : Bool) :
    request V b z early u adapt (encode q d s t r) =
      ⟨top z (b - (Draws.logs V t).sum) adapt,b - (Draws.logs V t).sum,early,u⟩ := by
  rw [request,encode_level]

theorem encode_accepted (a : Main.Data) (v i : ℕ) (E : Roots.Assignment) (q d : ℕ)
    (s t r : List ℕ) (x b z : ℝ) (early u adapt neg : Bool) :
    let D := b - (Draws.logs a.v t).sum
    accepted a v i E s x b z early u adapt neg (encode q d s t r) ↔
      t.Nodup ∧ (neg = true → 2*directEnd ≤ D) ∧
      (s,r) ∈ Term.words a v ⟨top z D adapt,D,early,u⟩ E ∧
      CRT.modulus a.b i E (Term.primes (s,r) t.toFinset) ∈ Large.mainRange x := by
  intro D
  rw [accepted,encode_primes,encode_late,encode_level,encode_request]

theorem unique {q : Pos m l → ℕ} (h₁ : p .shared = q .shared)
    (h₂ : p .extra = q .extra) (h₃ : p .short = q .short) (h₄ : primes p = primes q)
    (h₅ : late p = late q) : p = q := by
  simp only [primes,marks,late,longs,List.map_ofFn] at h₄ h₅
  funext i
  cases i with
  | shared => exact h₁
  | extra => exact h₂
  | short => exact h₃
  | mark i => exact congrFun (List.ofFn_injective h₄) i
  | long i => exact congrFun (List.ofFn_injective h₅) i

def codes (m l : ℕ) (x : ℝ) : Finset (Pos m l → ℕ) :=
  Fintype.piFinset fun _ => range (⌊log x * 10^23⌋₊+1)

theorem codes_card (m l : ℕ) (x : ℝ) :
    (codes m l x).card = (⌊log x * 10^23⌋₊+1)^(m+l+3) := by
  simp only [codes,Fintype.card_piFinset,card_range,prod_const,card_univ,pos_card]

theorem codes_mem {x : ℝ} (h : ∀ i, 1 ≤ p i ∧ (p i:ℝ) ≤ x) :
    (fun i => bin (p i)) ∈ codes m l x := by
  exact Fintype.mem_piFinset.mpr fun i =>
    mem_range.mpr (Nat.lt_succ_of_le (bin_bound (h i).1 (h i).2))

#print axioms encode_accepted
#print axioms unique
#print axioms codes_card
#print axioms codes_mem
end Gap287.G41.Slot
end
