import G41PanelLengths
import G41DoubleTickets
import G41DoubleWidths
import G41DoubleMass

noncomputable section G41DetectBind

/-! Charge the dyadic labels of the actual first square. The sheet
uses the original factorisation of each product, while each
occurrence of the same product has its own finite rank. -/
namespace Gap287.G41.Detector.Sheet.Binding
open Double Double.Rates Invoice Chart Finset Real Erdos287
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

variable {I J A B Y Z : Type} {k N m n : ℕ} {X Q : ℝ}
    {o : Bars (log X)} {α : ℤ} {f : Double.Family I J}
    {p : Plans f α A Y B Z} {β : ℕ → ℂ} {C : Finset ℕ}

abbrev Bucket (X : ℝ) := Dyads.Bins (bits (log X))

def grid (o : Bars (log X)) (N : ℕ) : Atlas (Bucket X) :=
  Dyads.board (bits (log X)) DICutoff.order (loScale o N o.a) (loScale o N o.b)

def boxes (o : Bars (log X)) (N : ℕ) :=
  axes (loScale o N o.a) (loScale o N o.b) (bits (log X))

def labels (o : Bars (log X)) (N : ℕ) (p : Plans f α A Y B Z) :=
  p.labels (grid o N) (discard (log X)) N

abbrev rowD (o : Bars (log X)) (N : ℕ) (b : Bucket X) :=
  Dyads.scale (loScale o N o.a) b.1

abbrev rowC (o : Bars (log X)) (N : ℕ) (b : Bucket X) :=
  Dyads.scale (loScale o N o.b) b.2

structure Chosen (o : Bars (log X)) (p : Plans f α A Y B Z) : Prop where
  left : ∀ x ∈ p.left.selected, Dyadic o.a (p.left.a x)
  right : ∀ y ∈ p.right.selected, Dyadic o.b (p.right.a y)
  lp : ∀ x ∈ p.left.selected, ‖p.left.ρ x‖ ≤ Rates.weights (log X)
  rp : ∀ y ∈ p.right.selected, ‖p.right.ρ y‖ ≤ Rates.weights (log X)

structure Range (o : Bars (log X)) (N : ℕ) (Q : ℝ) (p : Plans f α A Y B Z) : Prop where
  np : 0 < N
  nz : α ≠ 0
  amp : (α.natAbs:ℝ) ≤ small X
  q : ∀ y ∈ labels o N p, Q ≤ y.q
  fixed : ∀ y ∈ labels o N p, log y.q + o.ε ≤ 0.025*log X + Bars.margin (log X)
  aux : ∀ y ∈ labels o N p, log y.aux ≤ 2*(o.ε+Bars.margin (log X))
  shift : ∀ y ∈ labels o N p, log y.t.natAbs ≤ o.B-o.X+Bars.margin (log X)

def Edged (o : Bars (log X)) (N : ℕ) (β : ℕ → ℂ) (p : Plans f α A Y B Z) :=
  p.Edges N β (lowEnd N (log X)) (leftEnd o N o.a) (rightEnd o N o.a)
    (leftEnd o N o.b) (rightEnd o N o.b)

variable (t : Invoice.Scale k X) (c : Chosen o p) (r : Range o N Q p)
    (e : Edged o N β p) {y : Stamp (Bucket X)} (h : y ∈ labels o N p)

include t e h in
theorem endpoints (np : 0 < N) :
    |log (rowD o N y.bucket)-(o.NR-o.a)| ≤ slop (log X) ∧
    |log (rowC o N y.bucket)-(o.NR-o.b)| ≤ slop (log X) := by
  have z : p.Edges N β (lowEnd N (log X)) (leftEnd o N o.a) (rightEnd o N o.a)
      (leftEnd o N o.b) (rightEnd o N o.b) := e
  obtain ⟨u,v⟩ := z.range (k:=bits (log X)) (j:=DICutoff.order)
    (D:=discard (log X)) (t:=y) h
  exact ⟨dyad_location t np (zero_lt_one.trans_le (Dyads.scaleOne _ _))
          (Dyads.scaleLow _ _) u,
    dyad_location t np (zero_lt_one.trans_le (Dyads.scaleOne _ _))
          (Dyads.scaleLow _ _) v⟩

include t c h in
theorem left {i : A} (hi : i ∈ p.leftSlots C y) :
    |log (p.left.quotient y.δ₁ i)-o.a| ≤ slop (log X) := by
  have b := p.good (grid o N) (D:=discard (log X)) (N:=N) h
  obtain ⟨a,z,_⟩ := p.left.ok hi
  exact near t (c.left _ a) b.2.1 z

include t c h in
theorem right {j : B} (hj : j ∈ p.rightSlots C y) :
    |log (p.right.quotient y.δ₂ j)-o.b| ≤ slop (log X) := by
  have b := p.good (grid o N) (D:=discard (log X)) (N:=N) h
  obtain ⟨a,z,_⟩ := p.right.ok hj
  exact near t (c.right _ a) b.2.2.1 z

include c h in
theorem narrow {i u : A} {j v : B} (hi : i ∈ p.leftSlots C y) (hj : j ∈ p.rightSlots C y)
    (hu : u ∈ p.leftSlots C y) (hv : v ∈ p.rightSlots C y) :
    (p.panel (grid o N) C y).x i j ≤ 4*(p.panel (grid o N) C y).x u v := by
  have b := p.good (grid o N) (D:=discard (log X)) (N:=N) h
  have l := (c.left _ (p.left.ok hi).1).narrow (c.left _ (p.left.ok hu).1)
    (mem_Icc.mp b.2.1).1 (mem_filter.mp hi).2.1 (mem_filter.mp hu).2.1
  have a := (c.right _ (p.right.ok hj).1).narrow (c.right _ (p.right.ok hv).1)
    (mem_Icc.mp b.2.2.1).1 (mem_filter.mp hj).2.1 (mem_filter.mp hv).2.1
  apply le_trans (Nat.mul_le_mul l a)
  change 2*_* (2*_) ≤ 4*((p.left.a u/y.δ₁)*(p.right.a v/y.δ₂))
  exact le_of_eq (by ring)

include t c h in
theorem fee {i : A} {j : B} (hi : i ∈ p.leftSlots C y) (hj : j ∈ p.rightSlots C y) :
    ‖(p.sheet (grid o N) C y).weight i j‖ * budget o ≤ small X/2 := by
  let d := p.panel (grid o N) C y
  have w := product_limit (o:=o) t (d.onePos _ hi) (d.twoPos _ hj)
    (easier t (left t c h hi)) (easier t (right t c h hj))
  have u : ‖d.weight i j‖ ≤ small X^2 := by
    change ‖p.left.ρ i * star (p.right.ρ j)‖ ≤ _
    rw [norm_mul,norm_star,sq]
    have a := (tolerance_log t).2.2.2
    exact mul_le_mul ((c.lp _ (p.left.ok hi).1).trans a) ((c.rp _ (p.right.ok hj).1).trans a)
      (norm_nonneg _) t.sp.le
  have g := d.chargedBound hi hj (t.divisor w.2) u (exp_pos _) w.1
    (fun _ => 1) (fun _ => by simp)
  rw [mul_one] at g
  exact (mul_le_mul_of_nonneg_right g (exp_pos _).le).trans (coefficient_limit (o:=o) t)

theorem positive (y : Stamp (Bucket X)) : 0 < y.q ∧ 0 < y.aux := by
  have a := y.positive
  exact ⟨Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right a),Nat.pos_of_mul_pos_left a⟩

def ticket (r : Range o N Q p) (h : y ∈ labels o N p) : Face where
  δ := y.Δ
  α := oriented α y.t
  D := rowD o N y.bucket
  C := rowC o N y.bucket
  q := y.q
  t := y.t.natAbs
  aux := y.aux
  dp := (mem_Icc.mp (p.good (grid o N) (D:=discard (log X)) (N:=N) h).1).1
  nz := Int.natAbs_pos.mp (by rw [same_abs];exact Int.natAbs_pos.mpr r.nz)
  qp := (positive y).1
  tp := Int.natAbs_pos.mpr (p.good (grid o N) (D:=discard (log X)) (N:=N) h).2.2.2
  ap := (positive y).2
  positive := zero_lt_one.trans_le (Dyads.scaleOne ..)
  cp := zero_lt_one.trans_le (Dyads.scaleOne ..)

include t c r e h in
def account (C : Finset ℕ) : Account o Q (budget o) (boxes o N) (p.sheet (grid o N) C y) := by
  let z := ticket r h
  have v := endpoints t e h r.np
  have b := p.good (grid o N) (D:=discard (log X)) (N:=N) h
  refine ⟨z,?_,?_,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨z.dp,rfl,Nat.cast_pos.mpr z.qp,b.2.2.2,oriented_eq α _,?_,rfl,rfl,rfl⟩
    change (0:ℤ) < (y.aux:ℤ)*1
    rw [mul_one]
    exact Nat.cast_pos.mpr z.ap
  · exact (Int.natAbs_natCast _).symm
  · change y.aux = ((y.aux:ℤ)*1).natAbs
    simp
  · refine ⟨?_,?_,member_axes _ _ y.bucket,r.q _ h,r.fixed _ h,r.aux _ h,r.shift _ h,
      wide t v.2,wide t v.1⟩
    · exact (Nat.cast_le.mpr (mem_Icc.mp b.1).2).trans (tolerance_log t).2.2.1
    change ((oriented α y.t).natAbs:ℝ) ≤ _
    rw [same_abs]
    exact r.amp
  · exact fun _ hi => easier t (left t c h (C:=C) hi)
  · exact fun _ hj => easier t (right t c h (C:=C) hj)
  · exact fun _ hi _ hj _ hu _ hv => narrow c h (C:=C) hi hj hu hv
  · intro x hx
    exact axis_compare (o:=o) t z.cp z.positive
      ((p.panel (grid o N) C y).onePos _ hx) (left t c h (C:=C) hx) v.2 v.1
  exact fun _ hi _ hj => fee t c h (C:=C) hi hj

include t in
theorem ranks (l : Double.Multiplicity p.left.selected p.left.a m)
    (a : Double.Multiplicity p.right.selected p.right.a n)
    (u : (m:ℝ) ≤ Rates.weights (log X)) (v : (n:ℝ) ≤ Rates.weights (log X)) :
    ∃ k : ℕ, (k:ℝ) ≤ small X ∧ Tickets (labels o N p) (p.sheet (grid o N) C) k := by
  refine ⟨Tally.cost (discard (log X)) (Fintype.card (Bucket X)) m n,?_,?_⟩
  · unfold Tally.cost
    push_cast
    exact code_count t _ _ u v
  exact p.tickets (grid o N) C (labels o N p) (D:=discard (log X)) (N:=N)
    (Finset.Subset.refl _) l a

end Gap287.G41.Detector.Sheet.Binding
end G41DetectBind
