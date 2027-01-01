import G41Boxes

/-! Fixed classes can be separated before any absolute value is taken.
The signed subtraction in the centred kernel is retained. The coefficient
of each complete modulus remains inside the same class sum. -/
noncomputable section
namespace Gap287.G41.HB.Separate
open Finset Real
open scoped Classical
set_option maxHeartbeats 2000000

variable {F N : ℕ} {t a' : ZMod F} {K : ℕ → ℝ}

def classes (F : ℕ) [NeZero F] : Finset (ZMod F) := univ.filter IsUnit

theorem class_mem [NeZero F] : a' ∈ classes F ↔ IsUnit a' := by
  simp [classes]

theorem class_count [NeZero F] : (classes F).card ≤ F := by
  simpa [classes,card_univ,ZMod.card] using
    (card_filter_le (s := (univ : Finset (ZMod F))) (p := IsUnit))

def gate (a : ZMod F) (f : ℕ → ℝ) (n : ℕ) := if (n:ZMod F) = a then f n else 0

theorem gate_le (a : ZMod F) (f : ℕ → ℝ) (n : ℕ) : |gate a f n| ≤ |f n| := by
  unfold gate
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

def Single (t : ZMod F) (K : ℕ → ℝ) : Prop :=
  ∀ n, K n ≠ 0 → (n:ZMod F) = t

theorem Single.gates (s : Single t K) (ht : IsUnit t) (m n : ℕ) (h : K (m*n) ≠ 0) :
    IsUnit (n:ZMod F) ∧ (m:ZMod F) = t*(n:ZMod F)⁻¹ := by
  have e := s (m*n) h
  rw [Nat.cast_mul] at e
  have hu : IsUnit (n:ZMod F) := isUnit_of_mul_isUnit_right (by rw [e]; exact ht :
    IsUnit ((m:ZMod F)*n))
  exact ⟨hu,by rw [← e,mul_assoc,ZMod.mul_inv_of_unit _ hu,mul_one]⟩

def rect (S : Finset ℕ) (N : ℕ) (α β K : ℕ → ℝ) :=
  ∑ m ∈ S, α m * ∑ n ∈ Icc 1 N, β n * K (m*n)

theorem Single.separate [NeZero F] (s : Single t K) (ht : IsUnit t) (S : Finset ℕ)
    (N : ℕ) (α β : ℕ → ℝ) :
    rect S N α β K =
      ∑ a ∈ classes F, rect S N (gate (t*a⁻¹) α) (gate a β) K := by
  simp only [rect,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  by_cases z : K (m*n) = 0
  · simp [z]
  obtain ⟨u,e⟩ := s.gates ht m n z
  rw [sum_eq_single_of_mem (n:ZMod F) (class_mem.mpr u)]
  · simp [gate,e]
  intro b _ ne
  simp [gate,Ne.symm ne]

theorem Single.drop (s : Single t K) (ht : IsUnit t) (S : Finset ℕ)
    (N : ℕ) (α β : ℕ → ℝ) (a : ZMod F) :
    rect S N (gate (t*a⁻¹) α) (gate a β) K = rect S N α (gate a β) K := by
  simp only [rect,mul_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  by_cases z : K (m*n) = 0
  · simp [z]
  by_cases h : (n:ZMod F) = a
  · subst a
    rw [gate,ite_eq_left (s.gates ht m n z).2]
  simp [gate,h]

/-- A sufficient per-class cost, with no loss other than the actual class count. -/
theorem Single.price [NeZero F] (s : Single t K) (ht : IsUnit t) (S : Finset ℕ)
    (N : ℕ) (α β : ℕ → ℝ) {B : ℝ} (hp : 0 ≤ B)
    (h : ∀ a : ZMod F, IsUnit a → |rect S N (gate (t*a⁻¹) α) (gate a β) K| ≤ B/F) :
    |rect S N α β K| ≤ B := by
  rw [s.separate ht]
  have fp : (0:ℝ) < F := Nat.cast_pos.mpr (NeZero.pos F)
  calc
    _ ≤ ∑ _a ∈ classes F, B / F :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ e => h _ (class_mem.mp e))
    _ = ((classes F).card:ℝ)*(B/F) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (F:ℝ)*(B/F) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr class_count) (div_nonneg hp fp.le)
    _ = B := mul_div_cancel₀ _ fp.ne'

def restrict (T : Finset ℕ) (β : ℕ → ℝ) (n : ℕ) := if n ∈ T then β n else 0

theorem clip {T : Finset ℕ} (sub : T ⊆ Icc 1 N)
    (S : Finset ℕ) (α β K : ℕ → ℝ) :
    (∑ m ∈ S, α m * ∑ n ∈ T, β n * K (m*n)) = rect S N α (restrict T β) K := by
  unfold rect
  refine sum_congr rfl fun m _ => congrArg (α m * ·) ?_
  have h : (Icc 1 N).filter (fun n => n ∈ T) = T := by
    ext n
    exact mem_filter.trans ⟨And.right,fun hn => ⟨sub hn,hn⟩⟩
  conv_lhs => rw [← h,sum_filter]
  simp only [restrict,ite_mul,zero_mul]

section Actual
open Setup Center

variable {a : Main.Data} {v i j n : ℕ} {P : Finset Roots.Assignment}
  {c : Roots.Assignment → ℝ} {J : Finset ℕ} {A : Roots.Assignment}
  {x : ℝ} {r : Term.Request} {w : Cells.Row} {y : List ℕ}

theorem test_zero (h : ¬n ≡ a.b.T i a.b.r [MOD Setup.F a.b i]) :
    Center.test a i j A J n = 0 := by
  have g : ¬ CRT.Gate a.b i j A J n := fun e => h e.1
  simp [Center.test,g,h]

theorem kernel_zero (h : ¬n ≡ a.b.T i a.b.r [MOD Setup.F a.b i]) :
    kernel a v i j P c J x r n = 0 := by
  simp [kernel,test_zero h]

theorem direct : Single ((a.b.T i a.b.r:ℕ):ZMod (Setup.F a.b i))
    (directKernel a v i j P c w y x) := by
  intro n hn
  rw [ZMod.natCast_eq_natCast_iff]
  by_contra h
  exact hn (by simp [directKernel,Short.collect,Term.mix,kernel_zero h])

theorem ordered : Single ((a.b.T i a.b.r:ℕ):ZMod (Setup.F a.b i))
    (listKernel a v i j P c x) := by
  intro n hn
  rw [ZMod.natCast_eq_natCast_iff]
  by_contra h
  exact hn (kernel_zero h)

end Actual
#print axioms class_count
#print axioms Single.separate
#print axioms Single.drop
#print axioms Single.price
#print axioms clip
#print axioms direct
#print axioms ordered
end Gap287.G41.HB.Separate
end
