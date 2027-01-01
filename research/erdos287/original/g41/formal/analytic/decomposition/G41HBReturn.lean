import G41HBInput
import G41HBQuarter

/-! Sufficient rectangular estimates for the actual two centred tests.
The moving discrepancy is left unchanged. The short variable is in one
fixed unit class, and the complementary class is on the long variable. -/
noncomputable section
namespace Gap287.G41.HB.Windows
open Finset Real Separate
open scoped Classical
set_option maxHeartbeats 2800000

variable {F k j M U L N : ℕ} {x V t : ℝ} {b : Box x j} {a c : ZMod F}
  {K : ℕ → ℝ} {y z : List ℕ}

def Inside (x : ℝ) (M U : ℕ) (β : ℕ → ℕ → ℂ) : Prop :=
  ∀ m ∈ Icc M U, ∀ n, β 1 n ≠ 0 → 256*Thin.Y x < (m:ℝ)*n ∧ (m:ℝ)*n < x

def priceCap (x : ℝ) (n : ℕ) := (2+log x)^8 * (n.divisors.card:ℝ)^8

def Require (x : ℝ) (c : ZMod F) (K : ℕ → ℝ) (l u : ℝ) (max : ℕ → ℝ) : Prop :=
  ∀ (a : ZMod F) (M U N : ℕ) (α : ℕ → ℝ) (β : ℕ → ℕ → ℂ),
    Size x M U N → log N / log x ∈ Set.Icc l u → Square x M U α →
    Input x a N β → Inside x M U β → (∀ n, ‖β 1 n‖ ≤ max n) →
    |rect (Icc M U) N (gate (c*a⁻¹) α) (fun n => (β 1 n).re) K| ≤ Thin.Y x/F

theorem headClip (a : ZMod F) (L N : ℕ) :
    gate a (Separate.restrict ((Icc L N).filter Nat.Prime) (fun _ => 1)) =
      (fun n => (OrderBox.coeff L N a 1 n).re) := by
  funext n
  have one : n.Coprime 1 := Nat.coprime_one_right n
  simp only [gate,Separate.restrict,mem_filter,OrderBox.coeff]
  split_ifs <;> first | rfl | exfalso; tauto

theorem directClip (x : ℝ) (j : ℕ) (b : Box x j) (a : ZMod F) (L U : ℕ) :
    gate a (Separate.restrict (Icc L U) (WindowI.coeff x j b)) =
      (fun n => (directWeight x j b L U a 1 n).re) := by
  funext n
  have one : n.Coprime 1 := Nat.coprime_one_right n
  simp only [gate,Separate.restrict,directWeight,WindowII.fixedCoeff]
  split_ifs <;> first | rfl | exfalso; tauto

theorem headInside (e : OrderBox.Frame x M U L N) (a : ZMod F) :
    Inside x M U (OrderBox.coeff L N a) := by
  intro m hm n hn
  obtain ⟨s,u⟩ := mem_Icc.mp hm
  obtain ⟨l,r⟩ := mem_Icc.mp (OrderBox.support a 1 n hn).1
  exact ⟨e.low.trans_le (by gcongr),lt_of_le_of_lt (by gcongr) e.top⟩

theorem directInside (xp : 0 < x) (yp : 0 < Thin.Y x) (a : ZMod F)
    (j : ℕ) (b : Box x j) (t : ℝ) :
    Inside x (WindowI.loU x j b (Thin.delta x) t) (WindowI.hiU x j b t)
      (directWeight x j b (WindowI.loV x j b (Thin.Y x) (Thin.delta x) t)
        (WindowI.hiV x j b t) a) := by
  intro m hm n hn
  apply WindowI.inside xp yp hm
  by_contra e
  exact hn (by simp [directWeight,WindowII.fixedCoeff,e])

theorem orderedPiece [NeZero F] (h : Marked.Height k (log x)) (xp : 0 < x)
    (vp : 0 < V) (hF : (F:ℝ) ≤ exp ((log x)^(0.1:ℝ))) (hc : IsUnit c)
    (s : Single c K) (hy : j::z ∈ Switched.negativeSet)
    (e : OrderBox.Frame x M U L N) (r : Require x c K 0.0588 0.221 (fun _ => 1)) :
    |OrderBox.sample M U L N (Term.count V z) K| ≤ Thin.Y x := by
  have sub : (Icc L N).filter Nat.Prime ⊆ Icc 1 N :=
    (filter_subset _ _).trans (Icc_subset_Icc e.lp.pos le_rfl)
  have q := clip sub (Icc M U) (Term.count V z) (fun _ => 1) K
  simp only [one_mul] at q
  rw [OrderBox.sample,q]
  apply s.price hc _ _ _ _ (zero_le_one.trans (yt h xp))
  intro a ha
  rw [headClip]
  exact r a M U N _ _ (orderedSize h xp e) (orderedNu h e)
    (orderedSquare h xp vp hy e.mp U) (orderedInput h xp hF ha e) (headInside e a)
    (OrderBox.bound L N a 1)

theorem ordered [NeZero F] (h : Marked.Height k (log x)) (xp : 0 < x)
    (vp : 0 < V) (cap : V ≤ log x) (near : log x ≤ (1+0.0000000001)*V)
    (hF : (F:ℝ) ≤ exp ((log x)^(0.1:ℝ))) (hc : IsUnit c) (s : Single c K)
    (hy : y ∈ Switched.negativeSet) (r : Require x c K 0.0588 0.221 (fun _ => 1)) :
    Boxes.ordered V x y K := by
  intro j z eq lo hi t _
  subst y
  rcases OrderBox.classify vp xp h cap near lo hi t (Term.count V z) K with q|⟨M,U,L,N,e,q⟩
  · rw [q,abs_zero]
    exact zero_le_one.trans (yt h xp)
  rw [q]
  exact orderedPiece h xp vp hF hc s hy e r

theorem directPiece [NeZero F] (h : Marked.Height k (log x)) (xp : 0 < x)
    (hF : (F:ℝ) ≤ exp ((log x)^(0.1:ℝ))) (hc : IsUnit c) (s : Single c K)
    (hj : 1 ≤ j) (hj4 : j ≤ 4) (hb : b ∈ active x (Thin.Y x) j) (hII : TypeII x j b)
    (r : Require x c K 0.06499 0.33334 (priceCap x)) (t : ℝ) :
    |Overlap.rectangle x (Thin.Y x) (Thin.delta x) j b K t| ≤ Thin.Y x := by
  have yp := zero_lt_one.trans_le (yt h xp)
  rw [WindowII.formula xp yp]
  by_cases mu : WindowI.loU x j b (Thin.delta x) t ≤ WindowI.hiU x j b t
  · by_cases ln : WindowI.loV x j b (Thin.Y x) (Thin.delta x) t ≤ WindowI.hiV x j b t
    · have e := directSize h xp hj hj4 hb hII mu ln
      obtain ⟨_,_,l,u⟩ := WindowII.ranges x (Thin.Y x) hj hj4 b (Thin.delta x) t
      have sub := Icc_subset_Icc ((WindowI.positiveN x j b).trans_le l) u
      rw [clip sub]
      apply s.price hc _ _ _ _ yp.le
      intro a ha
      rw [directClip]
      exact r a _ _ _ _ _ e (directNu h xp hj hj4 hb hII).1
        (directSquare (xt h xp).le hj hj4 hb e.mp (e.bound h))
        (directInput h xp hF ha hj hj4 hb hII _ _) (directInside xp yp a j b t)
        (fun n => (WindowII.fixed_norm a 1 _ _ n).trans
          (WindowI.pointwise (xt h xp).le hj hj4 hb n))
    simp only [Icc_eq_empty_of_lt (lt_of_not_ge ln),sum_empty,mul_zero,sum_const_zero,abs_zero]
    exact yp.le
  rw [Icc_eq_empty_of_lt (lt_of_not_ge mu),sum_empty,abs_zero]
  exact yp.le

theorem prime [NeZero F] (h : Marked.Height k (log x)) (xp : 0 < x)
    (hF : (F:ℝ) ≤ exp ((log x)^(0.1:ℝ))) (hc : IsUnit c) (s : Single c K)
    (smooth : Smooth x K) (r : Require x c K 0.06499 0.33334 (priceCap x)) :
    Boxes.prime x K := by
  intro j hj hj4 b hb kind t ht
  rcases kind with hi|hii
  · obtain ⟨f,hf,e⟩ := WindowI.formula xp (zero_lt_one.trans_le (yt h xp)) hi
    rw [e]
    exact smooth j hj hj4 b hb hi f hf t ht
  exact directPiece h xp hF hc s hj hj4 hb hii r t

section Actual
open Setup Short Receipt

variable {w : Main.Data} {i v : ℕ}

def target (w : Main.Data) (i : ℕ) := ((w.b.T i w.b.r:ℕ):ZMod (Setup.F w.b i))

def HeadTest (w : Main.Data) (i j : ℕ) : Prop :=
  ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
    let z := Setup.x w.b w.M i t
    Require z (target w i)
      (Center.listKernel w 1 i j (supportSet w i j) (coefficient w i j) z) 0.0588 0.221 (fun _ => 1)

def PrimeTest (w : Main.Data) (i j : ℕ) : Prop :=
  ∀ r ∈ Cells.signedRows, ∀ y ∈ Price.pieces r.bins, ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
    let z := Setup.x w.b w.M i t
    let G := Center.directKernel w 1 i j (supportSet w i j) (coefficient w i j) r y z
    Smooth z G ∧ Require z (target w i) G 0.06499 0.33334 (priceCap z)

theorem reversedTest (s : Genuine w.b v) (big : cut ≤ w.M) (hi : i ∈ w.test.labels)
    (p : HeadTest w i j) : Boxes.reversedTest w i j := by
  intro y hy t ht
  have ctx := Center.context (a:=w) s big hi ht
  have r : 1 ≤ t ∧ t ≤ 3 := by rcases ht with rfl|rfl <;> norm_num
  have near := (Switched.endRange (b:=w.b) big hi r.1 r.2).2.2
  have htgt : IsUnit (target w i) := (ZMod.isUnit_iff_coprime _ _).mpr ctx.cop
  let _ : NeZero (Setup.F w.b i) := ⟨ctx.fp.ne'⟩
  exact ordered ctx.last ctx.pos (zero_lt_one.trans_le ctx.height.vp) ctx.lo near
    (fixedSize ctx) htgt Separate.ordered hy (p t ht)

theorem smoothTest (s : Genuine w.b v) (big : cut ≤ w.M) (hi : i ∈ w.test.labels)
    (p : PrimeTest w i j) : Boxes.smoothTest w i j := by
  intro r hr y hy t ht
  have ctx := Center.context (a:=w) s big hi ht
  have htgt : IsUnit (target w i) := (ZMod.isUnit_iff_coprime _ _).mpr ctx.cop
  let _ : NeZero (Setup.F w.b i) := ⟨ctx.fp.ne'⟩
  obtain ⟨a,b⟩ := p r hr y hy t ht
  exact prime ctx.last ctx.pos (fixedSize ctx) htgt Separate.direct a b

end Actual
#print axioms headClip
#print axioms directClip
#print axioms headInside
#print axioms directInside
#print axioms orderedPiece
#print axioms ordered
#print axioms directPiece
#print axioms prime
#print axioms reversedTest
#print axioms smoothTest
end Gap287.G41.HB.Windows
end
