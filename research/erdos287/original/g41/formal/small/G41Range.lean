import G41Small
import G41Multiplicity

/-! Split at the complete modulus, keeping the summation over actual
assignments, ordered marks and both decreasing sieve words intact. -/
noncomputable section
namespace Gap287.G41.Short
open Finset Term
open scoped Classical
set_option maxHeartbeats 3600000

def portion (P : ℕ → Prop) [DecidablePred P] (a : Main.Data) (v i j : ℕ)
    (F : Finset Roots.Assignment) (c : Roots.Assignment → ℝ) (J : Finset ℕ)
    (wt : ℕ → ℝ) (x m : ℝ) (r : Request) :=
  ∑ A ∈ F, c A * ∑ w ∈ words a v r A,
    if P (CRT.modulus a.b i A (primes w J)) then
      item a i j J A w wt x -
        Word.sign w.1 w.2 * (m/((CRT.modulus a.b i A (primes w J)).totient:ℝ))
    else 0

def within (D : Finset ℕ) (a : Main.Data) (v i j : ℕ)
    (F : Finset Roots.Assignment) (c : Roots.Assignment → ℝ) (J : Finset ℕ)
    (wt : ℕ → ℝ) (x m : ℝ) := portion (fun q => q ∈ D) a v i j F c J wt x m

def beyond (D : Finset ℕ) (a : Main.Data) (v i j : ℕ)
    (F : Finset Roots.Assignment) (c : Roots.Assignment → ℝ) (J : Finset ℕ)
    (wt : ℕ → ℝ) (x m : ℝ) := portion (fun q => q ∉ D) a v i j F c J wt x m

variable {a : Main.Data} {v i j q L : ℕ}
variable {F : Finset Roots.Assignment} {c : Roots.Assignment → ℝ}
variable {wt : ℕ → ℝ} {x m budget : ℝ} {D : Finset ℕ}

theorem split (D : Finset ℕ) (a : Main.Data) (v i j : ℕ)
    (F : Finset Roots.Assignment) (c : Roots.Assignment → ℝ) (J : Finset ℕ)
    (wt : ℕ → ℝ) (mass : ℝ → ℝ) (x : ℝ) (r : Request) :
    residual a v i j F c J wt mass x r =
      within D a v i j F c J wt x (mass x) r +
      beyond D a v i j F c J wt x (mass x) r := by
  unfold Term.residual Term.observed Term.expected within beyond portion
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  rw [← mul_sub,← mul_add,← sum_sub_distrib,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  by_cases h : CRT.modulus a.b i A (primes w J) ∈ D <;> simp [h]

variable (g : Setup.Genuine a.b v)
variable (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
variable (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (ne : i ≠ j)
variable (e : Roots.Expansion a v i j F c)
include g hi hj ne

private lemma oneTerm {A : Roots.Assignment} {w : Pair} {J : Finset ℕ} {r : Request}
    (b : Allowed a v r J) (ok : Roots.Valid a v i j A) (h : w ∈ words a v r A)
    {E : ℕ → ℝ} (ctrl : ∀ d ∈ D, 0 ≤ E d ∧ ∀ t : ℕ, t.Coprime d →
      |Marked.prior wt d t x - m/(d.totient:ℝ)| ≤ E d) :
    |if CRT.modulus a.b i A (primes w J) ∈ D then
      item a i j J A w wt x -
        Word.sign w.1 w.2 * (m/((CRT.modulus a.b i A (primes w J)).totient:ℝ))
    else 0| ≤
    ∑ d ∈ D, if CRT.modulus a.b i A (primes w J) = d then E d else 0 := by
  let u := CRT.modulus a.b i A (primes w J)
  change |if u ∈ D then _ else _| ≤ ∑ d ∈ D, if u = d then E d else 0
  rw [sum_ite_eq]
  by_cases mem : u ∈ D
  · obtain ⟨t,cp,f⟩ := reduced g hi hj ne b ok h
    rw [if_pos mem,if_pos mem,item,f,← mul_sub,abs_mul,Word.sign,abs_pow,
      abs_neg,abs_one,one_pow,one_mul]
    exact (ctrl u mem).2 t cp
  simp [mem]

omit g hi hj ne in
private lemma rotate {T : Finset (List ℕ)} (req : List ℕ → Request)
    (E : ℕ → ℝ) :
    (∑ t ∈ T, ∑ A ∈ F, |c A| * ∑ w ∈ words a v (req t) A, ∑ d ∈ D,
       if CRT.modulus a.b i A (primes w t.toFinset) = d then E d else 0) =
    ∑ d ∈ D, (∑ t ∈ T, ∑ A ∈ F, ∑ w ∈ words a v (req t) A,
       if CRT.modulus a.b i A (primes w t.toFinset) = d then |c A| else 0) * E d := by
  conv_rhs =>
    enter [2,d]
    rw [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  conv_rhs =>
    enter [2,d]
    rw [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_sum]
  conv_rhs =>
    enter [2,d]
    rw [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun d _ => by split <;> simp

include e
theorem aggregate {T : Finset (List ℕ)} {req : List ℕ → Request}
    (dp : ∀ q ∈ D, 0 < q) (avg : Average a.b.k D wt x m budget)
    (len : L ≤ 5) (tlen : ∀ t ∈ T, t.length = L)
    (ok : ∀ t ∈ T, Allowed a v (req t) t.toFinset) :
    (∑ t ∈ T, |within D a v i j F c t.toFinset wt x m (req t)|) ≤
      budget * (1+a.v)^(2*a.b.k) := by
  obtain ⟨E,ctrl,sum⟩ := avg
  calc
    _ ≤ ∑ t ∈ T, ∑ A ∈ F, |c A| * ∑ w ∈ words a v (req t) A, ∑ d ∈ D,
       if CRT.modulus a.b i A (primes w t.toFinset) = d then E d else 0 := by
        apply sum_le_sum
        intro t ht
        unfold within portion
        apply le_trans (abs_sum_le_sum_abs ..)
        apply sum_le_sum
        intro A hA
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ hw =>
          oneTerm g hi hj ne (ok t ht) (e.valid A hA) hw ctrl)
    _ = ∑ d ∈ D, (∑ t ∈ T, ∑ A ∈ F, ∑ w ∈ words a v (req t) A,
       if CRT.modulus a.b i A (primes w t.toFinset) = d then |c A| else 0) * E d :=
      rotate req E
    _ ≤ ∑ d ∈ D, Marked.loss a.b.k d * E d * (1+a.v)^(2*a.b.k) := by
        apply sum_le_sum
        intro d hd
        rw [mul_right_comm (Marked.loss ..)]
        exact mul_le_mul_of_nonneg_right (mult hi e (dp d hd) len tlen ok) (ctrl d hd).1
    _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right sum (by rw [two_mul, pow_add]; exact mul_self_nonneg _)

#print axioms split
#print axioms aggregate
end Gap287.G41.Short
