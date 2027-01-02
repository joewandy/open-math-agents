import Dispersion
import CompositeMoment

/-! Conditional geometric readout on the original integers. A single
arithmetic sample supplies all labels and every estimate at one maximum. -/
noncomputable section
namespace Gap287.G41.Direct
open Finset Moment Credit
set_option maxHeartbeats 3000000
variable {x : Main.Data} {a : ℝ}

theorem actual_rate (h : Main.H x) :
    35.0834257 < Moment.rate x.test x.d ∧ Moment.rate x.test x.d < 35.0834264 := by
  have eq : x.test.labels.card = x.b.k := card_range _
  rw [Moment.rate, eq]
  exact tight_rate x.b.size h

theorem actual_moments (big : Receipt.cut ≤ x.M) (h : Main.H x) (s : Main.Single x) :
    (∑ n ∈ x.test.nodes, short x.test n) ≤ 1.00001 ∧
    0.99999 * Moment.rate x.test x.d ≤ primeMass x.test ∧
    Projection x.test (Moment.rate x.test x.d) := by
  have l : Moment.Local x.test x.d :=
    ⟨s.mass, x.primeWeight, Main.logBound big, s.single, s.cross, s.extra, s.mixed⟩
  obtain ⟨lo, hi⟩ := actual_rate h
  have low : 35 ≤ Moment.rate x.test x.d := by linarith only [lo]
  exact ⟨s.mass, Moment.prime l low, projection_local l low (by linarith only [hi])⟩

theorem actual_by_J (big : Receipt.cut ≤ x.M) (h : Main.H x) (s : Main.Single x)
    (j : J x.test < 11.851648 * primeMass x.test) : Separated x.test := by
  obtain ⟨cap, hit, p⟩ := actual_moments big h s
  exact tighter p (actual_rate h).1.le cap hit j

/-- A way to supply the rate and moments if the unweighted and
single-prime estimates are available. No two-prime estimate is used. -/
theorem actual_inputs (big : Receipt.cut ≤ x.M) (h : Main.H x) (s : Main.Single x)
    (w : SwitchBounds x.test x.v a (Moment.rate x.test x.d)) :
    Tight x.test x.v a (Moment.rate x.test x.d) ∧ Projection x.test (Moment.rate x.test x.d) := by
  obtain ⟨cap, hit, p⟩ := actual_moments big h s
  obtain ⟨lo, hi⟩ := actual_rate h
  exact ⟨⟨w, lo.le, hi.le, cap, hit⟩, p⟩

def Certificate (x : Main.Data) : Prop :=
  ∃ a : ℝ, Tight x.test x.v a (Moment.rate x.test x.d) ∧
    (allB x.test x.v a - spare x.test x.v - D x.test 11 ≤ 2.767095 * primeMass x.test ∨
      (Projection x.test (Moment.rate x.test x.d) ∧
        allB x.test x.v a - spare x.test x.v ≤ 2.90635 * primeMass x.test))

theorem certify (h : Certificate x) : Separated x.test := by
  obtain ⟨a, w, m | ⟨p, m⟩⟩ := h
  · exact full_direct w m
  · exact full_projected w p m

theorem actual (big : Receipt.cut ≤ x.M) (s : Separated x.test) :
    ∃ n ∈ x.b.sample x.M, ∃ i ∈ range x.b.k, ∃ j ∈ range x.b.k,
      (x.b.T i n).Prime ∧ (x.b.T j n).Prime ∧
      ∃ z, 29970*x.M < 80001*z ∧ z+1 ≤ x.M ∧ x.b.T i n ∣ z ∧ x.b.T j n ∣ z+1 := by
  apply Grouped.extractPair big
  have ex (n j : ℕ) : Moment.count x.test n j = x.b.count n j :=
    Moment.countCard x.test n j
  unfold Separated at s
  simp only [ex] at s
  exact s

theorem from_separation (big : Receipt.cut ≤ x.M) (s : Separated x.test) :
    (∃ z, 29970*x.M < 80001*z ∧ z+1 ≤ x.M ∧ G33.Omitted x.M z) ∧ G33.Safe x.M := by
  obtain ⟨n,hn,_,hi,_,hj,pi,pj,z,lo,top,left,right⟩ := actual big s
  have missing : G33.Omitted x.M z := fun _ sub one =>
    ⟨G32.excluded (x.b.hit big hi hn pi).1 sub one left,
     G32.excluded (x.b.hit big hj hn pj).1 sub one right⟩
  exact ⟨⟨z,lo,top,missing⟩,G33.saved missing (by omega : z ≤ x.M) le_rfl (by omega)⟩

theorem gap (big : Receipt.cut ≤ x.M) (h : Certificate x) :
    (∃ z, 29970*x.M < 80001*z ∧ z+1 ≤ x.M ∧ G33.Omitted x.M z) ∧ G33.Safe x.M :=
  from_separation big (certify h)

def Ticket (m : ℕ) : Prop := ∃ x : Main.Data, x.M = m ∧ Certificate x

theorem h2 (r : Grouped.Sampled Ticket) :
    OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1.H2 ↔ Receipt.Below Receipt.cut := by
  apply Grouped.reduce
  intro m hm big upper
  obtain ⟨x, eq, s⟩ := r m hm big upper
  subst m
  obtain ⟨n,hn,_,hi,_,hj,pi,pj,z,lo,up,d,e⟩ := actual big (certify s)
  exact ⟨z,_,_,lo,up,d,e,fun _ l u =>
    ⟨Grouped.durable _ big hi hn pi l u, Grouped.durable _ big hj hn pj l u⟩⟩

#print axioms actual_rate
#print axioms actual_moments
#print axioms actual_by_J
#print axioms actual_inputs
#print axioms certify
#print axioms actual
#print axioms from_separation
#print axioms gap
#print axioms h2
end Gap287.G41.Direct
