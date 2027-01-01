import G41H2Grid

/-! A counterexample forces a whole interval of failures. This makes
a mean square variation of the two tail targets sufficient. -/
noncomputable section
namespace Gap287.G41.Receipt
open Finset Setup Short
open scoped Classical
set_option maxHeartbeats 3500000

def Direct (e : ℝ) (a : Main.Data) (i j : ℕ) :=
  ∀ r ∈ Cells.signedRows, ∀ y ∈ Price.pieces r.bins, ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
    |right a 1 i j (supportSet a i j) (coefficient a i j) r y (x a.b a.M i t)| ≤
      Term.allowance a (x a.b a.M i t) / 2 * e

def SwitchedBound (e : ℝ) (a : Main.Data) (i j : ℕ) :=
  ∀ y ∈ Switched.negativeSet, ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
    |tail a 1 i j (supportSet a i j) (coefficient a i j) y (x a.b a.M i t)| ≤
      Term.allowance a (x a.b a.M i t) / 2 * e

def Majorizes (e : ℕ → ℝ) (M : ℕ) :=
  let a := PairReturn.sample M
  ∀ i ∈ a.test.labels, ∀ j ∈ a.test.labels, a.b.g i = a.b.g j → i ≠ j →
    Direct (e M) a i j ∧ SwitchedBound (e M) a i j

private lemma fit {a d z : ℝ} (pos : 0 < a) (small : a^2 ≤ 1) (h : |z| ≤ d*a) :
    |z| ≤ d := by
  have u : a ≤ 1 := by nlinarith
  have p : 0 ≤ d := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) pos
  exact h.trans (mul_le_of_le_one_right p u)

variable {e : ℕ → ℝ} {M B Y : ℕ}

theorem sufficient (cap : Majorizes e M) (pos : 0 < e M) (small : e M ^ 2 ≤ 1) :
    Short.Remaining M := by
  intro i hi j hj g ne
  obtain ⟨d,s⟩ := cap i hi j hj g ne
  exact ⟨fun r hr y hy t ht => fit pos small (d r hr y hy t ht),
    fun y hy t ht => fit pos small (s y hy t ht)⟩

/-- One interval of estimates for a dyadic Y. The upper limit respects
the strict endpoint even if it cuts off the last interval. -/
def Mean (e : ℕ → ℝ) (T Y : ℕ) : Prop :=
  65 * (∑ m ∈ Ico Y (min (4*Y) T), (e m)^2) < Y

private lemma somePoint {T : ℕ} (l : 65*Y ≤ 64*B) (u : B < 4*Y) (bt : B < T)
    (cost : Mean e T Y) : ∃ m : ℕ, Y ≤ m ∧ m ≤ B ∧ 64*B ≤ 65*m ∧ (e m)^2 ≤ 1 := by
  let I := Ioc (64*B/65) B
  have cover : I ⊆ Ico Y (min (4*Y) T) := by
    intro m hm
    obtain ⟨a,b⟩ := mem_Ioc.mp hm
    exact mem_Ico.mpr ⟨by omega,lt_min (b.trans_lt u) (b.trans_lt bt)⟩
  by_contra! missed
  have heavy : ∀ m ∈ I, (1:ℝ) ≤ (e m)^2 := by
    intro m hm
    obtain ⟨a,b⟩ := mem_Ioc.mp hm
    exact (missed m (by omega) b (by omega)).le
  have card : Y ≤ 65*I.card := by
    unfold I
    rw [Nat.card_Ioc]
    omega
  have v : (Y:ℝ) ≤ 65*(I.card:ℝ) := by exact_mod_cast card
  have w : (I.card:ℝ) ≤ ∑ m ∈ I, (e m)^2 := by
    simpa using Finset.sum_le_sum heavy
  have subset := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m => (e m)^2)
    cover (fun _ _ _ => sq_nonneg _)
  exact (not_lt_of_ge (v.trans (mul_le_mul_of_nonneg_left (w.trans subset) (by norm_num)))) cost

private lemma chooseScale (r : ℕ) (start : 65*2^r ≤ 64*B) :
    ∃ n : ℕ, 2^r ≤ 2^n ∧ 65*2^n ≤ 64*B ∧ B < 4*2^n := by
  have l : 2^r ≤ 64*B/65 := by omega
  let n := Nat.log 2 (64*B/65)
  have p := (lt_of_lt_of_le (pow_pos (by decide) _) l).ne'
  have d := Nat.le_log_of_pow_le (by decide : 1 < 2) l
  have lo : 2^n ≤ 64*B/65 := Nat.pow_log_le_self 2 p
  have hi : 64*B/65 < 2^(n+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hi
  exact ⟨n,Nat.pow_le_pow_right (by decide) d,by omega,by omega⟩

private lemma atTower (r D : ℕ) (eq : D = Family.threshold r) (start : 65*D ≤ 64*B) :
    ∃ n : ℕ, D ≤ 2^n ∧ 65*2^n ≤ 64*B ∧ B < 4*2^n := by
  subst D
  exact chooseScale (2^r) start

/-- An L² bound on one and the same majorant for all labelled errors,
over one interval per power of two. -/
def Averaged (T : ℕ) : Prop :=
  ∃ e : ℕ → ℝ, (∀ m, cut ≤ m → m < T → 0 < e m ∧ Majorizes e m) ∧
    ∀ n : ℕ, cut ≤ 2^n → 2^n < T → Mean e T (2^n)

theorem fromMean {T : ℕ} (cost : Averaged T) (hi : B < T)
    (start : 65*cut ≤ 64*B) :
    ∃ m : ℕ, cut ≤ m ∧ m ≤ B ∧ 64*B ≤ 65*m ∧ Short.Remaining m := by
  obtain ⟨n,base,lo,up⟩ := atTower (Family.exponent 4083 4079) cut rfl start
  obtain ⟨e,h,me⟩ := cost
  have l : 2^n ≤ B := by clear * - lo; omega
  obtain ⟨m,d,b,w,v⟩ := somePoint lo up hi (me _ base (l.trans_lt hi))
  obtain ⟨p,g⟩ := h m (base.trans d) (b.trans_lt hi)
  exact ⟨m,base.trans d,b,w,sufficient g p v⟩

#print axioms sufficient
#print axioms fromMean
end Gap287.G41.Receipt
