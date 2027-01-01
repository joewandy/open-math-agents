import G41TermCRT
import G41RootExpansion

/-! The exact residue-class discrepancy tested at each of the two real
endpoints. The auxiliary weights and the signed words are inside the sum.
This is a linear statistic of a single input sequence. -/
noncomputable section
namespace Gap287.G41.Term
open Finset Rosser Partner
open scoped Classical
set_option maxHeartbeats 3000000

def observed (a : Main.Data) (v i j : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (J : Finset ℕ) (wt : ℕ → ℝ) (x : ℝ) (q : Request) :=
  ∑ A ∈ F, c A * ∑ w ∈ words a v q A, item a i j J A w wt x

def expected (a : Main.Data) (v i : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (J : Finset ℕ) (X : ℝ) (q : Request) :=
  ∑ A ∈ F, c A * ∑ w ∈ words a v q A,
    Word.sign w.1 w.2 * (X/((CRT.modulus a.b i A (primes w J)).totient:ℝ))

def residual (a : Main.Data) (v i j : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (J : Finset ℕ)
    (wt : ℕ → ℝ) (mass : ℝ → ℝ) (x : ℝ) (q : Request) :=
  observed a v i j F c J wt x q - expected a v i F c J (mass x) q

def evaluatedAt (a : Main.Data) (v i j : ℕ) (J : Finset ℕ) (wt : ℕ → ℝ) (q : Request) :=
  ∑ n ∈ a.test.nodes, wt (a.b.T i n) * ((a.unmarked {i,j} n)^2 * marks a j J n *
    onInput (Setup.Z a.b.k) v a.v (hit (a.b.T j n)) q)

def width (a : Main.Data) (i : ℕ) (mass : ℝ → ℝ) :=
  (mass (ReverseMain.right a i)-mass (ReverseMain.left a i)) / ((Setup.F a.b i).totient:ℝ)

variable {a : Main.Data} {v i j : ℕ} {F : Finset Roots.Assignment}
variable {c : Roots.Assignment → ℝ} {J : Finset ℕ} {q : Request}

theorem recover (g : Setup.Genuine a.b v) (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels)
    (b : Allowed a v q J) (e : Roots.Expansion a v i j F c) (wt : ℕ → ℝ) :
    observed a v i j F c J wt (ReverseMain.right a i) q -
    observed a v i j F c J wt (ReverseMain.left a i) q =
    evaluatedAt a v i j J wt q := by
  unfold observed evaluatedAt
  simp_rw [← evaluated g e hj b, mul_sum]
  rw [← sum_sub_distrib,sum_comm (s := a.test.nodes)]
  apply sum_congr rfl
  intro A hA
  simp only [← mul_sub,← sum_sub_distrib]
  rw [sum_comm (s := a.test.nodes)]
  apply sum_congr rfl
  intro w hw
  rw [pull g big hi hj b (e.valid A hA) hw,mul_sum]
  apply sum_congr rfl
  intro n _
  ring

theorem atEndpoints (g : Setup.Genuine a.b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels)
    (b : Allowed a v q J) (e : Roots.Expansion a v i j F c) (wt : ℕ → ℝ) (mass : ℝ → ℝ) :
    residual a v i j F c J wt mass (ReverseMain.right a i) q -
    residual a v i j F c J wt mass (ReverseMain.left a i) q =
    evaluatedAt a v i j J wt q - width a i mass * main a v i j q * (∏ p ∈ J, Odds.prior p) := by
  rw [residual,residual,sub_sub_sub_comm,recover g big hi hj b e,
    expected,expected,mainTerm g hi b e,mainTerm g hi b e,width,sub_div]
  ring

theorem mixture {d : ℝ} (pos : Bool) (f g : Request → ℝ) :
    mix pos d f - mix pos d g = mix pos d (fun q => f q-g q) := by
  cases pos <;> simp only [mix,Bool.false_eq_true,if_false,if_true]
  split <;> ring

theorem mixSum {α : Type} (B : Finset α) (pos : Bool) (d : ℝ)
    (f : α → Request → ℝ) :
    mix pos d (fun q => ∑ n ∈ B, f n q) = ∑ n ∈ B, mix pos d (f n) := by
  cases pos <;> simp only [mix,Bool.false_eq_true,if_false,if_true]
  by_cases h : 2*directEnd ≤ d <;> simp [h,sum_sub_distrib]

theorem mixScalar (pos : Bool) (d z : ℝ) (f : Request → ℝ) :
    mix pos d (fun q => z*f q) = z*mix pos d f := by
  cases pos <;> simp only [mix,Bool.false_eq_true,if_false,if_true]
  split <;> ring

#print axioms recover
#print axioms atEndpoints
#print axioms mixture
#print axioms mixSum
#print axioms mixScalar
end Gap287.G41.Term
