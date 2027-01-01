import G41SheetCounted
import G41PanelReturn

noncomputable section G41DetectPayoff

/-! Translate individual factor intervals and counts into all the
costs charged to the two choices. No disjointness between different
factorizations of an integer is needed. -/
namespace Gap287.G41.Roster.Data
open Finset Double Real Detector Detector.Chart Detector.Sheet
open Detector.Sheet.Binding
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {U V W L H : Type} (z : Data U V W L H)
  {X Q S R : ℝ} {m : ℕ} {o : Bars (log X)}
  {i : Row U} {j : Col V W L H}

structure Fees : Prop where
  shared : ∀ u ∈ z.s.set, ‖z.s.wt u‖ ≤ 1
  first : ∀ v ∈ z.a.set, ‖z.a.wt v‖ ≤ 1
  second : ∀ w ∈ z.b.set, ‖z.b.wt w‖ ≤ 1
  last : ∀ l ∈ z.c.set, ‖z.c.wt l‖ ≤ 1
  aux : ∀ h ∈ z.aux, ‖z.coeff h‖ ≤ 1

structure Intervals (o : Bars (log X)) (Q S R : ℝ) : Prop where
  q : ∀ h ∈ z.aux, Q ≤ z.q h ∧ (z.q h:ℝ) ≤ 2*Q
  d : ∀ h ∈ z.aux, Dyadic o.ε (z.d h)
  s : ∀ i ∈ z.outside, S ≤ z.common i ∧ (z.common i:ℝ) ≤ 2*S
  r : ∀ i ∈ z.outside, ∀ j ∈ z.inside i, R ≤ z.rest j ∧ (z.rest j:ℝ) ≤ 2*R
  a : ∀ i ∈ z.outside, ∀ j ∈ z.inside i, Dyadic o.a (z.first (pair j))
  b : ∀ i ∈ z.outside, ∀ j ∈ z.inside i, Dyadic o.b (z.a.size j.1)

structure Counts (m : ℕ) : Prop where
  out : Multiplicity z.outside z.common m
  inn : ∀ i ∈ z.outside, Multiplicity (z.inside i) z.rest m
  a : Multiplicity (z.seen.image pair) z.first m
  b : Multiplicity (z.seen.image Prod.fst) z.a.size m
  c : ∀ i ∈ z.outside, Multiplicity ((z.inside i).image (fun j => j.2.2)) z.firstRest m
  d : ∀ i ∈ z.outside, Multiplicity ((z.inside i).image Prod.snd) z.secondRest m

variable {z} (e : z.Sound) (c : Intervals z o Q S R) (w : z.Fees)
    (k : z.Counts m)

theorem cheap {a b : ℂ} (h : ‖a‖ ≤ 1) (g : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h).trans g

include w in
theorem fees (h : j ∈ z.inside i) : ‖z.c.wt j.2.2.1*z.coeff j.2.2.2‖ ≤ 1 ∧
    ‖z.b.wt j.2.1 * (z.c.wt j.2.2.1*z.coeff j.2.2.2)‖ ≤ 1 ∧
    ‖z.innerWeight j‖ ≤ 1 := by
  obtain ⟨a,b,c,d⟩ := slots h
  have x := cheap (w.last _ c) (w.aux _ d)
  have y := cheap (w.second _ b) x
  exact ⟨x,y,cheap (w.first _ a) y⟩

include c in
theorem firstChoice (h : j ∈ z.seen) :
    Dyadic o.a (z.first (pair j)) ∧ Dyadic o.b (z.a.size j.1) := by
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp h
  exact ⟨c.a _ hi _ hj,c.b _ hi _ hj⟩

theorem width {a : ℝ} {n u : ℕ} (h : Dyadic a n)
    (l : 0 < n*u) (t : ((n*u:ℕ):ℝ) ≤ 2*R) :
    0 < u ∧ (u:ℝ) ≤ Binding.remaining R a := by
  have up : 0 < u := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at l;omega)
  refine ⟨up,?_⟩
  rw [Binding.remaining,← mul_div_assoc,le_div_iff₀ (exp_pos a),mul_comm (u:ℝ)]
  rw [Nat.cast_mul] at t
  exact (mul_le_mul_of_nonneg_right h.1 (Nat.cast_nonneg _)).trans t

include c w in
theorem chosen : Chosen o (z.plans e) := by
  have k₀ : 1 ≤ Rates.weights (log X) :=
    Real.one_le_exp (Real.rpow_nonneg o.positive.le _)
  constructor
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (firstChoice c hj).1
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (firstChoice c hj).2
  · intro x hx
    obtain ⟨a,b,_⟩ := lead₁ hx
    exact (cheap (w.first _ a) (w.second _ b)).trans k₀
  intro x hx
  exact (w.first _ (lead₂ hx).1).trans k₀

include c in
theorem outer : Outer o Q S (z.plans e) := by
  constructor
  · intro i hi
    obtain ⟨j,hj⟩ := full hi
    change Q ≤ (i.2.1:ℝ) ∧ (i.2.1:ℝ) ≤ 2*Q
    rw [← qeq hj]
    exact c.q _ (slots hj).2.2.2
  · intro u hu
    obtain ⟨a,b,_⟩ := (z.family e).mem.mp hu
    rw [Double.Family.fst,(parts e a b).1]
    exact (c.s _ a).1
  · intro i _ x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (c.d _ (slots hj).2.2.2).2
  intro i _ x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact (c.d _ (slots hj).2.2.2).2

include c w k in
theorem inventory (r : 0 < R) (mp : 0 < m) (up : (m:ℝ) ≤ Rates.weights (log X)) :
    Inventory o R (z.plans e) m m := by
  have k₀ : 1 ≤ Rates.weights (log X) :=
    Real.one_le_exp (Real.rpow_nonneg o.positive.le _)
  have l := chosen e c w
  have kp := zero_le_one.trans k₀
  have a (t : ℝ) : 0 ≤ Binding.remaining R t := by unfold Binding.remaining; positivity
  have b (t : ℝ) : 0 ≤ Binding.limit t := by unfold Binding.limit; positivity
  refine ⟨⟨a _,b _,b _,kp,k.c,?_,?_,fun _ hx => (l.left _ hx).2,?_⟩,
    ⟨a _,b _,b _,kp,k.d,?_,?_,fun _ hx => (l.right _ hx).2,?_⟩,k.a,k.b,mp,mp,up,up⟩
  · intro i hi x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have p := Nat.pos_of_ne_zero (Nat.squarefree_mul_iff.mp (sq hj)).2.2.ne_zero
    have u := (c.r i hi j hj).2
    rw [split₁] at p u
    exact width (c.a _ hi _ hj) p u
  · intro i _ x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (c.d _ (slots hj).2.2.2).2
  · intro i _ x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (fees w hj).1.trans k₀
  · intro i hi x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have p := Nat.pos_of_ne_zero (Nat.squarefree_mul_iff.mp (sq hj)).2.2.ne_zero
    have u := (c.r i hi j hj).2
    rw [split₂] at p u
    exact width (c.b _ hi _ hj) p u
  · intro i _ x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (c.d _ (slots hj).2.2.2).2
  intro i _ x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact (fees w hj).2.1.trans k₀

end Gap287.G41.Roster.Data
end G41DetectPayoff
