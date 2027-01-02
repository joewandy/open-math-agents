import G41Scale
import G41Polynomial
import G41Price
import G41Raw

/-! Return from estimates on the actual sampled polynomials to a gap.
No shared estimates are silently assumed across different samples. -/
noncomputable section
namespace Gap287.G41.Main
open Finset Real
open scoped Classical
set_option maxHeartbeats 2400000

structure Data where
  b : Forms
  M : ℕ
  R : ℕ
  w : ℝ
  w' : ℝ
  balanced : ∀ j ∈ range 11, 11*((range b.k).filter fun i => b.g i = j).card = b.k

namespace Data
variable (a : Data)

def v := Length.V a.b a.M
def I := Polynomial.I a.b.k a.v a.R
def J := Polynomial.J a.b.k a.v a.R
def d := Rate.intensity a.v a.w a.I a.J
def unmarked (E : Finset ℕ) := Polynomial.poly a.b.k a.v a.R a.b.T none E
def test : Moment.Sample where
  nodes := a.b.sample a.M
  labels := range a.b.k
  g := a.b.g
  T := a.b.T
  P := a.unmarked ∅
  Z := Polynomial.component a.b.k a.v a.w a.R a.b.T
  w := 1/(Length.mass a.b a.M * a.I^a.b.k)
  wp := by
    have n : 0 ≤ Length.mass a.b a.M := by unfold Length.mass Length.X;positivity
    have i : 0 ≤ a.I := by unfold I Polynomial.I; apply sum_nonneg; intro m _; positivity
    positivity
  group := fun i hi => mem_range.mpr (a.b.rangeG i hi)
  equal := fun j hj => by rw [card_range];exact a.balanced j hj

def primeWeight (i n : ℕ) : ℝ :=
  if (a.b.T i n).Prime then log (a.b.T i n:ℝ)/a.v else 0

end Data

variable {a : Data}
theorem logBound (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (i) (hi : i ∈ a.test.labels) (n) (hn : n ∈ a.test.nodes) :
    Moment.one a.test i n ≤ a.primeWeight i n ∧
    a.primeWeight i n ≤ Moment.one a.test i n + 0.000001 / (a.test.labels.card:ℝ) := by
  have v := Length.logPower a.b big
  obtain ⟨l,h⟩ := Length.forms a.b big hi hn
  change (if (a.b.T i n).Prime then (1:ℝ) else 0) ≤ _ ∧ _ ≤
    (if (a.b.T i n).Prime then (1:ℝ) else 0) + 0.000001/((range a.b.k).card:ℝ)
  rw [Data.primeWeight,card_range]
  split
  · exact ⟨(one_le_div v).mpr l,h⟩
  · exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩

/-- The actual single-prime and untested obligations after normalising
by N₀ I^k. A log weight at one marked label stays in the mixed estimate. -/
structure Single (a : Data) : Prop where
  mass : ∑ n ∈ a.test.nodes, Moment.short a.test n ≤ 1.00001
  single : ∀ i ∈ a.test.labels,
    0.999999*a.d ≤ ∑ n ∈ a.test.nodes, Moment.short a.test n * a.primeWeight i n ∧
    ∑ n ∈ a.test.nodes, Moment.short a.test n * a.primeWeight i n ≤ 1.00001*a.d
  cross : ∀ i ∈ a.test.labels, ∑ n ∈ a.test.nodes,
    a.test.w*a.test.P n*a.test.Z i n ≤ 0.00001*a.d
  extra : ∀ i ∈ a.test.labels, ∀ j ∈ a.test.labels, ∑ n ∈ a.test.nodes,
    a.test.w*a.test.Z i n*a.test.Z j n ≤ (if i=j then 0.47401*a.d else 0) + 0.00001*a.d^2
  mixed : ∀ i ∈ a.test.labels, ∀ j ∈ a.test.labels,
    (if i=j then 0.473991*a.d else 0) - 0.00001*a.d^2 ≤
      ∑ n ∈ a.test.nodes, a.test.w*a.test.P n*a.test.Z i n*a.primeWeight j n

def H (a : Data) := Rate.Harmonic a.b.k a.v a.w a.w' a.I a.J

/-- Two signed averages on the same class. The price certificate and
the two distribution estimates must share the coefficient table. -/
def Pair (a : Data) (p : Test.Prices) := ∀ i ∈ a.test.labels, ∀ j ∈ a.test.labels,
  a.b.g i = a.b.g j → i ≠ j →
   Test.upper a.test a.v (a.unmarked {i,j}) i j Test.direct ≤
     (p.μ+0.00015*p.vol+p.err₁)*a.d^2 ∧
   Test.upper a.test a.v (a.unmarked {i,j}) i j Test.reverse ≤
     (3.511*p.ν+p.err₂)*a.d^2

variable {p : Test.Prices}
variable (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
include big

theorem pairCost (pr : Pair a p) : Moment.Pairs a.test a.d := by
  intro i hi j hj g diff
  obtain ⟨u,v⟩ := pr i hi j hj g diff
  have bigger (k) (hk : k ∈ a.test.labels) (n) (hn : n ∈ a.test.nodes) :
      a.v ≤ log (a.b.T k n:ℝ) := (Length.forms a.b big hk hn).1
  have vp : 0 < a.v := Length.logPower a.b big
  apply Test.paid a.test a.v (a.unmarked {i,j}) i j p u v vp bigger hi hj
  intro n hn pi pj
  apply Polynomial.erase vp
  intro k hk
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact ⟨pi,bigger _ hi n hn⟩
  · exact ⟨pj,bigger _ hj n hn⟩

theorem moments (h : H a) (s : Single a) (pr : Pair a p) :
    a.b.Inputs a.M a.test.P (Moment.long a.test) a.test.w (Moment.rate a.test a.d) := by
  have l : Moment.Local a.test a.d :=
    ⟨s.mass,a.primeWeight,logBound big,s.single,s.cross,s.extra,s.mixed⟩
  have hr : 35 < Moment.rate a.test a.d ∧ Moment.rate a.test a.d < 36 := by
    have eq : a.test.labels.card = a.b.k := card_range _
    rw [Moment.rate,eq]
    exact Rate.fromHarmonics a.b.size h
  have ex (n j : ℕ) : Moment.count a.test n j = a.b.count n j :=
    Moment.countCard a.test n j
  have x := Moment.prime l hr.1.le
  have y := Moment.second l (pairCost big pr)
  have z := Moment.markLong l hr.1.le hr.2.le
  simp only [Moment.total,ex] at x y z
  exact ⟨a.test.wp,hr.1.le,s.mass,x,y,Moment.cross l,Moment.longCost l,z⟩

theorem gap (h : H a) (s : Single a) (pr : Pair a p) :
    (∃ z, 29970*a.M < 80001*z ∧ z+1 ≤ a.M ∧ G33.Omitted a.M z) ∧ G33.Safe a.M :=
  Forms.allStarts big (moments big h s pr)

omit big in
theorem prescribed (ha : a.M = Family.maximum 8200) (h : H a) (s : Single a) (pr : Pair a p) :
    G33.Safe (Family.maximum 8200) := by
  have lo : Family.threshold (Family.exponent 4083 4079) ≤ a.M := by
    rw [ha]
    exact (Family.current 8200).mpr (by decide)
  exact ha ▸ (gap lo h s pr).2

#print axioms logBound
#print axioms pairCost
#print axioms moments
#print axioms gap
#print axioms prescribed
end Gap287.G41.Main
