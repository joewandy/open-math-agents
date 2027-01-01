import G41DoubleLayout
import G41DoubleFilter
import G41DoubleTrials

/-! Sum physical discards before counting the possible inner moduli. A
surviving physical triple pays the two divisor counts only once. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

def discardedTriple (w : Window) (D : ℕ) (β : ℕ → ℂ) (x y : Atom) : Trial :=
  fun m n u => bad D x y m n ∧ seen w β x y m n u

def intersect (w : Window) (f : Family I J) (i : I) (d : ℕ) (β : ℕ → ℂ) : Trial :=
  fun m n u => ∃ j ∈ f.inside i, ∃ k ∈ f.inside i,
    delta (f.atom i j) (f.atom i k) = d ∧ seen w β (f.atom i j) (f.atom i k) m n u

def anyDiscard (w : Window) (f : Family I J) (i : I) (D : ℕ) (β : ℕ → ℂ) : Trial :=
  fun m n u => ∃ j ∈ f.inside i, ∃ k ∈ f.inside i,
    discardedTriple w D β (f.atom i j) (f.atom i k) m n u

theorem hitsCount (h : Hits w f N P β) (i : I) (hi : i ∈ f.outside) :
    (∑ j ∈ f.inside i, ∑ k ∈ f.inside i, physical w D N β (f.atom i j) (f.atom i k)) ≤
      P^2 * trials N w.Y (anyDiscard w f i D β) := by
  let A (jk : J × J) := discardedTriple w D β (f.atom i jk.1) (f.atom i jk.2)
  change (∑ j ∈ f.inside i, ∑ k ∈ f.inside i, trials N w.Y (A (j,k))) ≤ _
  rw [← sum_product (f:=fun jk => trials N w.Y (A jk))]
  apply sumTrials N w.Y _ A
  intro m hm n hn u hu
  by_cases z : anyDiscard w f i D β m n u
  · rw [show mark (anyDiscard w f i D β m n u) = 1 from ite_eq_left z,mul_one]
    obtain ⟨j,-,k,-,-,a,b,c,-⟩ := z
    have e := h i hi u hu c
    rw [pow_two]
    apply le_trans _ (mul_le_mul (e m hm a) (e n hn b)
      (sum_nonneg fun _ _ => mark0 _) ((sum_nonneg fun _ _ => mark0 _).trans (e m hm a)))
    rw [sum_mul_sum,sum_product]
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro k _
    rw [← markAnd]
    exact markImp fun t => t.2.2.2.2
  rw [show mark (anyDiscard w f i D β m n u) = 0 from ite_eq_right z,mul_zero]
  apply sum_nonpos
  intro jk hjk
  exact le_of_eq (show mark (A jk m n u) = 0 from ite_eq_right fun t =>
    z ⟨_,(mem_product.mp hjk).1,_,(mem_product.mp hjk).2,t⟩)

theorem arriveAt {x y : Atom} {m n u q a b : ℕ}
    (p : Hit x u m) (r : Hit y u n)
    (dx : q ∣ x.q) (dy : q ∣ y.q) (ha : x.c ≡ a [MOD q]) (hb : y.c ≡ b [MOD q]) :
    arrival q a b m n u := by
  have l := (Nat.ModEq.of_dvd dx p).trans ha
  have f' := (Nat.ModEq.of_dvd dy r).trans hb
  have t := l.symm.mul_right n
  rw [Nat.mul_right_comm u m n] at t
  exact ⟨⟨(hitUnits p).2.of_dvd_right dx, t.trans (f'.mul_right m)⟩,l⟩

namespace Layout
variable (g : Layout w f D F H U P S R)
include g

theorem yBound : (w.Y:ℝ) ≤ w.M*P := w.size.trans (mul_le_mul_of_nonneg_left g.cp w.mp.le)

theorem long {i : I} (hi : i ∈ f.outside) {d : ℕ} (hd : d ≤ U) :
    ((g.shared i * d:ℕ):ℝ) ≤ w.M := by
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (Nat.cast_nonneg _)).trans
    (g.maxLong i hi)

theorem sharedBound {i : I} (hi : i ∈ f.outside) : (g.shared i:ℝ) ≤ w.M := by
  simpa using g.long hi g.up

theorem above {i : I} (hi : i ∈ f.outside) {j : J} (hj : j ∈ f.inside i)
    {d : ℕ} (hd : d ∣ (f.atom i j).r) : g.shared i * d ∣ (f.atom i j).q := by
  rw [Atom.q,(g.valid _ hi _ hj).1]
  exact Nat.mul_dvd_mul_left _ hd

theorem intersectionCost (A : Targets g) {i : I} (hi : i ∈ f.outside)
    {d : ℕ} (hd : d ∈ Ioc D U) :
    trials N w.Y (intersect w f i d β) ≤
      (P^2*(2*w.M*P/S)) * (((N:ℝ)^2/S) * ((d:ℝ)^2)⁻¹ + N*(d:ℝ)⁻¹) := by
  have dp := g.dp.trans (mem_Ioc.mp hd).1
  have du := (mem_Ioc.mp hd).2
  have lo : S*d ≤ ((g.shared i*d:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (g.low i hi) (by positivity)
  obtain ⟨L,lc,le,lt⟩ := A i hi d (mem_Icc.mpr ⟨dp,du⟩)
  apply le_trans _ (arrivalScale g.spos dp g.pp lo (g.long hi du) g.yBound)
  apply arrivalMany _ _ L lc le
  intro m n u e
  obtain ⟨j,hj,k,hk,eq,-,-,-,l,r⟩ := e
  have dj : d ∣ (f.atom i j).r := eq ▸ Nat.gcd_dvd_left _ (f.atom i k).r
  have dk : d ∣ (f.atom i k).r := eq ▸ Nat.gcd_dvd_right (f.atom i j).r _
  obtain ⟨a,ha,ua⟩ := lt j hj dj
  obtain ⟨b,hb,ub⟩ := lt k hk dk
  exact ⟨a,ha,b,hb,arriveAt l r (g.above hi hj dj) (g.above hi hk dk) ua ub⟩

theorem disjunction {i : I} (hi : i ∈ f.outside) (m n u : ℕ)
    (z : anyDiscard w f i D β m n u) :
    removal D (g.shared i) (g.base i) m n u ∨
      ∃ d ∈ Ioc D U, intersect w f i d β m n u := by
  obtain ⟨j,hj,k,hk,e,v⟩ := z
  rcases e with h|h
  · exact Or.inr ⟨_,mem_Ioc.mpr ⟨h,(Nat.gcd_le_left _ (f.atom i j).rp).trans
      (g.bound _ hi _ hj)⟩,j,hj,k,hk,rfl,v⟩
  have div {j : J} (hj : j ∈ f.inside i) : g.shared i ∣ (f.atom i j).q := by
    rw [Atom.q,(g.valid _ hi _ hj).1]
    exact dvd_mul_right _ _
  have a := arriveAt v.2.2.2.1 v.2.2.2.2 (div hj) (div hk)
    (g.valid _ hi _ hj).2 (g.valid _ hi _ hk).2
  exact Or.inl ⟨⟨a.1,h⟩,a.2⟩

def tripleCost (D N : ℕ) (M P S : ℝ) :=
  smallBill D N S * (2*M*P/S) +
    (P^2*(2*M*P/S)) * ((N:ℝ)^2/S/D + N*P)

def physicalCost (D N : ℕ) (M P S : ℝ) := S*P * (P^2*tripleCost D N M P S)

theorem tripleCost0 (N : ℕ) : 0 ≤ tripleCost D N w.M P S := by
  have sp := g.spos
  have mp := w.mp
  have pp := g.p0
  have t := smallBill0 D N sp.le
  unfold tripleCost
  positivity

theorem tripleBound (A : Targets g) {i : I} (hi : i ∈ f.outside) :
    trials N w.Y (anyDiscard w f i D β) ≤ tripleCost D N w.M P S := by
  have sp := g.spos
  have mp := w.mp
  have pp := g.p0
  apply (trialsAdd _ _ (V:=removal D (g.shared i) (g.base i))
    (W:=fun m n u => ∃ d ∈ Ioc D U, intersect w f i d β m n u) (g.disjunction hi)).trans
  apply add_le_add
  · apply (removalCost _ _ g.dp (g.baseUnit _ hi)).trans
    exact mul_le_mul (smallBillAnti _ _ sp (g.low _ hi))
      (longProgress sp g.pp (g.low _ hi) (g.sharedBound hi) g.yBound)
      (by positivity) (smallBill0 _ _ sp.le)
  apply (trialsUnion _ _ (Ioc D U) (fun d => intersect w f i d β) (fun _ _ _ h => h)).trans
  apply (sum_le_sum (fun _ hd => g.intersectionCost A hi hd)).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (tailPrice D U g.dp (A:=(N:ℝ)^2/S) (B:=N) (by positivity) (by positivity)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left g.lg (Nat.cast_nonneg _)))

theorem physicalBound (A : Targets g) (h : Hits w f N P β) :
    (∑ t ∈ f.indices, physical w D N β (f.fst t) (f.snd t)) ≤ physicalCost D N w.M P S := by
  rw [f.sumReal]
  apply sumCap g.outer (mul_nonneg (sq_nonneg _) (g.tripleCost0 N))
  intro i hi
  exact (hitsCount h i hi).trans (mul_le_mul_of_nonneg_left (g.tripleBound A hi) (sq_nonneg _))

#print axioms intersectionCost
#print axioms tripleBound
#print axioms physicalBound
end Layout
end Gap287.G41.Double
