import CompositeMoment

/-! Ordered distinct labels of the same group at one actual argument. -/
noncomputable section
namespace Gap287.G41.Direct.Pair
open Finset Moment Credit Signed
open scoped Classical
set_option maxHeartbeats 3000000

/-- Both orders of every pair occur. The erase is by label, not by value. -/
def cross (b : Sample) (F G : ℕ → ℝ) :=
  ∑ n ∈ b.nodes, short b n * ∑ g ∈ range 11,
    ∑ i ∈ labelSet b g, ∑ j ∈ (labelSet b g).erase i,
      F (b.T i n) * G (b.T j n)

def W (b : Sample) (F : ℕ → ℝ) := cross b F F

def diagonal (b : Sample) (F : ℕ → ℝ) := mass b (fun t => (F t)^2)

/-- This two-slot identity is independent of signs and prime counts. -/
theorem expand (b : Sample) (F G : ℕ → ℝ) :
    cross b F G + mass b (fun t => F t * G t) =
    ∑ n ∈ b.nodes, short b n * ∑ g ∈ range 11, inGroup b F n g * inGroup b G n g := by
  unfold cross mass inGroup
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← mul_add, ← sum_add_distrib]
  refine congrArg (short b n * ·) (sum_congr rfl fun g _ => ?_)
  rw [← sum_add_distrib, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  exact sum_erase_add _ _ hi

theorem symmetric (b : Sample) (F G : ℕ → ℝ) : cross b F G = cross b G F := by
  have z : mass b (fun t => F t * G t) = mass b (fun t => G t * F t) := by
    simp_rw [mul_comm (F _) (G _)]
  have p := expand b F G
  rw [z] at p
  simp_rw [mul_comm (inGroup b F _ _) (inGroup b G _ _)] at p
  exact add_right_cancel (p.trans (expand b G F).symm)

theorem second (b : Sample) (F : ℕ → ℝ) : U₂ b F = diagonal b F + W b F := by
  rw [add_comm, diagonal, W, U₂]
  simp only [sq]
  exact (expand b F F).symm

theorem cross_add (b : Sample) (F G L : ℕ → ℝ) :
    cross b (F + G) L = cross b F L + cross b G L := by
  simp only [cross, Pi.add_apply, add_mul, sum_add_distrib, mul_add]

theorem cross_sub (b : Sample) (F G L : ℕ → ℝ) :
    cross b (F - G) L = cross b F L - cross b G L := by
  simp only [cross, Pi.sub_apply, sub_mul, sum_sub_distrib, mul_sub]

theorem W_sum (b : Sample) (F G : ℕ → ℝ) :
    W b (F + G) = W b F + 2 * cross b F G + W b G := by
  unfold W
  rw [cross_add, symmetric b F (F+G), symmetric b G (F+G), cross_add, cross_add,
    symmetric b G F]
  ring

theorem signed_point (f₁ f₂ g₁ g₂ : ℝ) :
    f₁*f₂ = f₁*g₂ + g₁*f₂ - g₁*g₂ + (f₁-g₁)*(f₂-g₂) := by ring

/-- The last term keeps its actual sign. It need not be nonnegative
since there is no diagonal in the ordered sum. -/
theorem signed (b : Sample) (F G : ℕ → ℝ) :
    W b F = cross b F G + cross b G F - W b G + W b (F-G) := by
  unfold W
  rw [cross_sub, symmetric b F (F-G), symmetric b G (F-G), cross_sub, cross_sub]
  ring

theorem signed_symm (b : Sample) (F G : ℕ → ℝ) :
    W b F = 2 * cross b F G - W b G + W b (F-G) := by
  have e := signed b F G
  rw [symmetric b G F] at e
  linarith only [e]


/-- The strict lower cutoff is X^(4/65), with v = log X. There is no
exception for the reserved prime in the composite score. -/
def eligible (v : ℝ) (t : ℕ) : Prop :=
  Squarefree t ∧ ∀ p ∈ t.primeFactors, (4:ℝ)/65 * v < Real.log (p : ℝ)

/-- A is the signed divisor score from the paper argument in Coupled.md.
Its numerical estimates remain hypotheses. -/
def slot (v : ℝ) (A : ℕ → ℝ) (r t : ℕ) :=
  if eligible v t ∧ t.primeFactors.card = r then max (A t) 0 else 0

def F23 (v : ℝ) (A : ℕ → ℝ) := slot v A 2 + slot v A 3

theorem value (v : ℝ) (A : ℕ → ℝ) (t : ℕ) :
    F23 v A t = if eligible v t ∧ (t.primeFactors.card = 2 ∨ t.primeFactors.card = 3)
      then max (A t) 0 else 0 := by
  by_cases h : eligible v t
  · by_cases k : t.primeFactors.card = 2
    · simp [F23, slot, h, k]
    · simp [F23, slot, h, k]
  · simp [F23, slot, h]

theorem test (v : ℝ) (A : ℕ → ℝ) (prime : ∀ t : ℕ, t.Prime → A t = 1) :
    Signed.Test A (F23 v A) := by
  refine ⟨prime, ?_, ?_, ?_⟩
  · intro t p
    simp [value, p.primeFactors]
  · intro t
    rw [value]
    split
    · exact le_max_right _ _
    · exact le_rfl
  · intro t
    rw [value]
    split
    · exact le_rfl
    · exact le_max_right _ _

theorem lengths (b : Sample) (v : ℝ) (A : ℕ → ℝ) :
    W b (F23 v A) =
      W b (slot v A 2) + 2 * cross b (slot v A 2) (slot v A 3) + W b (slot v A 3) :=
  W_sum b _ _

#print axioms expand
#print axioms symmetric
#print axioms second
#print axioms W_sum
#print axioms signed_point
#print axioms signed
#print axioms signed_symm
#print axioms value
#print axioms test
#print axioms lengths
end Gap287.G41.Direct.Pair
