import G41TailCharge
import G41H2

/-! The new tests imply the *original* two estimates and therefore
both the ordered-list theorem and the receipt transfer. -/
noncomputable section
namespace Gap287.G41.Large
open Setup Short Receipt Finset Real
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 3200000

def directTest (a : Main.Data) (i j : ℕ) : Prop :=
  ∀ r ∈ Cells.signedRows, ∀ y ∈ Price.pieces r.bins, ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
    let z := x a.b a.M i t
    |directSum (mainRange z) a 1 i j (supportSet a i j) (coefficient a i j) r y z| ≤
      Term.allowance a z / 4

def switchedTest (a : Main.Data) (i j : ℕ) : Prop :=
  ∀ y ∈ Switched.negativeSet, ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
    let z := x a.b a.M i t
    |listSum (mainRange z) a 1 i j (supportSet a i j) (coefficient a i j) y z| ≤
      Term.allowance a z / 4

def needed (M : ℕ) : Prop :=
  let a := PairReturn.sample M
  ∀ i ∈ a.test.labels, ∀ j ∈ a.test.labels, a.b.g i = a.b.g j → i ≠ j →
    directTest a i j ∧ switchedTest a i j

theorem support {k q : ℕ} {z : ℝ} (h : Marked.Height k (log z)) (p : 0 < z)
    (m : q ∈ mainRange z) :
    z^(0.49999999999:ℝ) < (q:ℝ) ∧ (q:ℝ) ≤ z^(0.596585:ℝ) ∧
      (q.divisors.card:ℝ) < exp ((log z)^(0.03:ℝ)) := by
  obtain ⟨mn,e⟩ := mem_filter.mp m
  obtain ⟨t,w⟩ := mem_sdiff.mp mn
  obtain ⟨l,u⟩ := mem_Icc.mp t
  have n : edge z < q := lt_of_not_ge fun s => w (mem_Icc.mpr ⟨l,s⟩)
  have v := zero_lt_one.trans_le h.vp
  have huge : 10^11 ≤ (log z)^(0.9:ℝ) := by
    have c : ((log z)^(0.005:ℝ))^3 ≤ (log z)^(0.9:ℝ) := by
      rw [← rpow_mul_natCast v.le]
      exact rpow_le_rpow_of_exponent_le h.vp (by norm_num)
    exact (show (10:ℝ)^11 ≤ (100000:ℝ)^3 by norm_num).trans
      ((pow_le_pow_left₀ (by norm_num) h.large.le 3).trans c)
  have a := mul_le_mul_of_nonneg_right huge (rpow_pos_of_pos v (0.1:ℝ)).le
  rw [← rpow_add v,show (0.9:ℝ)+0.1=1 by norm_num,rpow_one] at a
  refine ⟨?_,(Nat.cast_le.mpr u).trans (Nat.floor_le (by positivity)),lt_of_not_ge e⟩
  refine lt_of_le_of_lt ?_ (Nat.lt_of_floor_lt (a := exp (log z/2 - (log z)^(0.1:ℝ))) n)
  rw [rpow_def_of_pos p,exp_le_exp]
  linarith only [a]

private lemma endpoints {t : ℝ} (h : t = 2.997 ∨ t = 2.999) : 1 ≤ t ∧ t ≤ 3 := by
  rcases h with rfl|rfl <;> norm_num

variable {M : ℕ} (big : cut ≤ M)
include big

theorem original (test : needed M) : Short.Remaining M := by
  let s := chosenSpec 1 (Or.inl rfl)
  let a := PairReturn.sample M
  intro i hi j hj hg ne
  obtain ⟨d,l⟩ := test i hi j hj hg ne
  have e := expansion s big hi hj ne
  constructor
  · intro r hr y hy t ht
    obtain ⟨u,v⟩ := endpoints ht
    obtain ⟨p,lo,_⟩ := height (a:=a) big hi u v
    exact finishPrime s big hi hj ne e Loaded.source p lo (Marked.endHeight a.b big hi u v)
      (Term.plain _ (Length.logPower a.b big)) hr hy (d _ hr _ hy t ht)
  intro y hy t ht
  obtain ⟨u,v⟩ := endpoints ht
  obtain ⟨p,lo,up⟩ := height (a:=a) big hi u v
  exact finishList s big hi hj ne e Loaded.source p lo up (Marked.endHeight a.b big hi u v)
    hy (l _ hy t ht)

theorem gap (test : needed M) :
    (∃ z, 29970*M < 80001*z ∧ z+1 ≤ M ∧ G33.Omitted M z) ∧ G33.Safe M :=
  Reduction.gap big (original big test)

omit big in
theorem at8200 (test : needed (Family.maximum 8200)) :
    Arithmetic.Located (Family.maximum 8200) ∧ G33.Safe (Family.maximum 8200) ∧
      Strip29.Clear (Family.maximum 8200) := by
  have u := original ((Family.current 8200).mpr (by decide)) test
  exact ⟨(Reduction.at8200 u).1,(Reduction.at8200 u).2,H2.at8200 u⟩

omit big in
theorem receipt (grid : ∀ M, Grid M → cut ≤ M → M < originalTop → needed M) :
    OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1.H2 ↔ Below cut :=
  H2.receipt fun M g l u => original l (grid M g l u)

theorem failure {B : ℕ} (bad : ¬ Strip29.Clear B) (u : M ≤ B) (c : 64*B ≤ 65*M) :
    ¬ needed M := fun t => (H2.failInterval bad M big u c).2 (original big t)


#print axioms support
#print axioms original
#print axioms gap
#print axioms at8200
#print axioms receipt
#print axioms failure
end Gap287.G41.Large
