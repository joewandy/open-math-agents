import G41Near

/-! Preserve the active CRT class, signs, marks and both endpoints.
The original sums split into two parts paid in absolute value and a
third part on a common finite set of complete moduli. -/
noncomputable section
namespace Gap287.G41.Large
open Real Finset Term Rosser
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 800000

def extent (x : ℝ) := Icc 1 ⌊x^(0.596585:ℝ)⌋₊
def removed (x : ℝ) := (extent x \ near x).filter (exceptional (log x))
def mainRange (x : ℝ) := (extent x \ near x).filter fun q => ¬ exceptional (log x) q

variable {a : Main.Data} {v i j : ℕ} {F : Finset Roots.Assignment}
variable {c : Roots.Assignment → ℝ} {r : Cells.Row} {t y : List ℕ}
variable {x m b : ℝ} {wt : ℕ → ℝ} {D : Finset ℕ} {q : Request}

theorem removedAvg (h : Marked.Height a.b.k (log x)) (xp : 0 < x) (z : Light wt x m) :
    Short.Average a.b.k (removed x) wt x m (Error.loss x) := by
  refine paysRare h xp z ?_ fun _ hq => (mem_filter.mp hq).2
  have xo := (one_le_exp_iff.mpr (zero_le_one.trans h.vp)).trans_eq (exp_log xp)
  intro l hl
  exact Icc_subset_Icc le_rfl (Nat.floor_mono (rpow_le_self_of_one_le xo (by norm_num)))
    (mem_sdiff.mp (mem_filter.mp hl).1).1

theorem restrict {D' : Finset ℕ} {k : ℕ} (z : D' ⊆ D)
    (h : Short.Average k D wt x m b) : Short.Average k D' wt x m b := by
  obtain ⟨E,ctrl,cost⟩ := h
  refine ⟨E,fun l hl => ctrl l (z hl),?_⟩
  exact (sum_le_sum_of_subset_of_nonneg z fun l hl _ =>
    mul_nonneg (by unfold Marked.loss; positivity) (ctrl l hl).1).trans cost

variable (g : Setup.Genuine a.b v)
variable (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
variable (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (ne : i ≠ j)
variable (e : Roots.Expansion a v i j F c)
include g big hi e

theorem divide (xp : 0 < x) (lx : a.v ≤ log x) (sub : D ⊆ near x)
    (act : Bounded a v t q b) (ub : b ≤ 0.57158) :
    Short.beyond D a v i j F c t.toFinset wt x m q =
      Short.within (near x \ D) a v i j F c t.toFinset wt x m q +
      Short.within (removed x) a v i j F c t.toFinset wt x m q +
      Short.within (mainRange x) a v i j F c t.toFinset wt x m q := by
  unfold Short.beyond Short.within Short.portion
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro A hA
  rw [← mul_add,← mul_add,← sum_add_distrib,← sum_add_distrib]
  apply congrArg (c A * ·)
  apply sum_congr rfl
  intro w hw
  let l := CRT.modulus a.b i A (primes w t.toFinset)
  have u : l ∈ extent x := within g big hi (e.valid _ hA) act ub hw xp lx
  by_cases n : l ∈ near x
  · by_cases d : l ∈ D <;> unfold l at n d <;> simp [removed,mainRange,n,d]
  have d : l ∉ D := fun h => n (sub h)
  by_cases s : exceptional (log x) l <;> unfold l at u n d s <;>
    simp [removed,mainRange,u,n,d,s]


def directSum (D : Finset ℕ) (a : Main.Data) (v i j : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (r : Cells.Row) (y : List ℕ) (x : ℝ) :=
  Short.collect a r y fun t => Short.within D a v i j F c t.toFinset (fun n => Λ n) x x

def listSum (D : Finset ℕ) (a : Main.Data) (v i j : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (y : List ℕ) (x : ℝ) :=
  Short.within D a v i j F c ∅ (Term.count a.v y) x (Term.mass a.v y x) Term.switched

omit g big hi e in
theorem primeSub (h : Marked.Height a.b.k (log x)) :
    Marked.moduli 1 x ⊆ near x := by
  intro p hp
  obtain ⟨l,u⟩ := (Marked.memModuli.mp hp).1
  exact mem_Icc.mpr ⟨l,Nat.le_floor (u.trans (exp_le_exp.mpr (by
    linarith only [h.small,h.vp])))⟩

omit g big hi e in
theorem productSub (h : Marked.Height a.b.k (log x)) (lx : a.v ≤ log x) :
    Short.small a.v ⊆ near x := by
  unfold Short.small near edge
  apply Icc_subset_Icc le_rfl (Nat.floor_mono ?_)
  exact exp_le_exp.mpr (by linarith only [h.small,h.vp,lx])

theorem divideProduct (xp : 0 < x) (lx : a.v ≤ log x)
    (h : Marked.Height a.b.k (log x)) :
    Short.tail a v i j F c y x =
      listSum (near x \ Short.small a.v) a v i j F c y x +
      listSum (removed x) a v i j F c y x +
      listSum (mainRange x) a v i j F c y x := by
  have z := divide (wt:=Term.count a.v y) (m:=Term.mass a.v y x) g big hi e xp lx
    (productSub h lx) (reversed a v) (by norm_num)
  rw [List.toFinset_nil] at z
  exact z

theorem divideDirect (xp : 0 < x) (lx : a.v ≤ log x) (h : Marked.Height a.b.k (log x))
    (sv : ReservedSmall a v) (hr : r ∈ Cells.signedRows) (hy : y ∈ Price.pieces r.bins) :
    Short.right a v i j F c r y x =
      directSum (near x \ Marked.moduli 1 x) a v i j F c r y x +
      directSum (removed x) a v i j F c r y x +
      directSum (mainRange x) a v i j F c r y x := by
  unfold Short.right directSum Short.collect
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  let d := DirectTerms.level a.v r y t
  have b (u : Request) (z : u.z ≤ directEnd) (du : u.d = d)
      (first : u.late = false → 2*u.z ≤ u.d) :=
    divide (wt:=fun n => Λ n) (m:=x) g big hi e xp lx (primeSub h)
      (direct big sv hr hy ht z du first) le_rfl
  unfold mix
  split
  · exact b (up (min directEnd (d/2)) d) (min_le_left ..) rfl (by simp [up])
  split
  · rename_i l
    dsimp only
    rw [b ⟨directEnd,d,true,false⟩ le_rfl rfl (fun _ => l),
        b (up directEnd d) le_rfl rfl (by simp [up]),
        b ⟨directEnd,d,false,true⟩ le_rfl rfl (by simp)]
    ring
  simp


#print axioms removedAvg
#print axioms restrict
#print axioms divide
#print axioms primeSub
#print axioms productSub
#print axioms divideProduct
#print axioms divideDirect
end Gap287.G41.Large
