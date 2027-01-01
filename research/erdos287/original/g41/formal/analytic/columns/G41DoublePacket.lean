import G41DoubleFree

/-! Finite phase identity on an enlarged rectangle. A packet groups
rows sharing q, Δ, d₁,d₂, α and t. The coefficients can depend jointly
on the row label, both chosen inner factors and frequency. They are fixed
before the sums on j,c,z. No original short variables are used here. -/
noncomputable section
namespace Gap287.G41.Double
open Gap287.G41.Projection
open scoped Classical
set_option maxHeartbeats 2400000

open Finset

def individual (p : Base) (r : Row) (c z : ℤ) : ℂ :=
  if IsCoprime (p.Δ*r.a₁*z) (r.a₂*c) then
    wave (Bridge.inner p r c (chooseResidue (p.Δ*r.a₁*z) (r.a₂*c) 1)) else 0

def dual (p : Base) (r r' : Row) (s : Projection.Split) (c z : ℤ) : ℂ :=
  if IsCoprime (s.U p*z) (s.V*c) then wave (jointPhase p r r' s c z) else 0

theorem individualPair {p : Base} {r r' : Row} {s : Projection.Split} {c : ℤ}
    (f : Factors s r r') (hc : IsCoprime (s.U p) s.V)
    (non : r.a₂*c ≠ 0) (z : ℤ) :
    individual p r c z * star (individual p r' c z) = dual p r r' s c z := by
  unfold individual dual
  simp only [Bridge.units f hc]
  by_cases a : IsCoprime (p.Δ*r.a₁*z) (r.a₂*c)
  · by_cases b : IsCoprime (p.Δ*r'.a₁*z) (r'.a₂*c)
    · rw [ite_eq_left a,ite_eq_left b,ite_eq_left (And.intro a b),
        diffWave,freePairWave f hc non (chooseSpec a 1) (chooseSpec b 1)]
    simp [b]
  simp [a]

universe u
structure Packet (T : Type u) where
  p : Base
  positive : 0 < p.R
  slots : Finset T
  row : T → Row
  weight : T → ℂ
  rotation : T → ℤ
  split : T → T → Projection.Split
  unit : ∀ i ∈ slots, IsCoprime p.R (row i).a
  loc : ∀ i ∈ slots, rotation i ∈ Ico 0 p.R
  retain : ∀ i ∈ slots, Bridge.Retain {p with j := rotation i} (row i)
  non : ∀ i ∈ slots, (row i).a₂ ≠ 0
  factor : ∀ i ∈ slots, ∀ j ∈ slots, Factors (split i j) (row i) (row j)
  colour : ∀ i ∈ slots, ∀ j ∈ slots, IsCoprime ((split i j).U p) (split i j).V
  C : Finset ℤ
  Z : Finset ℤ
  cnz : ∀ c ∈ C, c ≠ 0
  smooth : ℤ → ℤ → ℝ
  pos : ∀ c ∈ C, ∀ z ∈ Z, 0 ≤ smooth c z

namespace Packet
variable {T : Type u} (a : Packet T) {i j : T}

def diff (i j : T) := (a.row i).h*(a.row j).a-(a.row j).h*(a.row i).a

theorem same (hi : i ∈ a.slots) (hj : j ∈ a.slots) :
    a.p.R ∣ a.diff i j ↔ a.rotation i = a.rotation j := by
  have bi := mem_Ico.mp (a.loc i hi)
  have ei : (a.row i).h ≡ a.rotation i*(a.row i).a [ZMOD a.p.R] :=
    (a.retain i hi).frozen
  have ej : (a.row j).h ≡ a.rotation j*(a.row j).a [ZMOD a.p.R] :=
    (a.retain j hj).frozen
  rw [diff,projection a.positive (a.unit i hi)]
  constructor
  · rintro ⟨x,hx,_⟩
    have aux {k : T} (hk : k ∈ a.slots) (e : (a.row k).h ≡ x*(a.row k).a [ZMOD a.p.R]) :
        a.rotation k = x := by
      have b := mem_Ico.mp (a.loc k hk)
      have v := a.retain k hk
      apply uniqueClass (a.unit k hk) (b := (a.row k).a)
        (h := (a.row k).h) (k := (a.row k).h)
      · exact ⟨b.1,b.2,v.frozen,v.frozen⟩
      exact ⟨hx.1,hx.2.1,e,e⟩
    exact (aux hi hx.2.2.1).trans (aux hj hx.2.2.2).symm
  intro e
  rw [← e] at ej
  have u : Joins a.p.R (a.row i).a (a.row j).a (a.row i).h (a.row j).h (a.rotation i) :=
    ⟨bi.1,bi.2,ei,ej⟩
  exact ⟨_,u,fun _ h => uniqueClass (a.unit i hi) h u⟩

theorem quotient (hi : i ∈ a.slots) (hj : j ∈ a.slots) (e : a.p.R ∣ a.diff i j) :
    let s := a.split i j
    let l := s.det (a.row i) (a.row j)
    a.diff i j = a.p.d₁*a.p.d₂*s.G*l ∧ a.p.q*a.p.Δ ∣ l ∧
      s.F*(a.row i).h-s.E*(a.row j).h = l*(a.p.d₁*a.p.d₂) := by
  have u := a.retain j hj
  rw [← (a.same hi hj).mp e] at u
  have nz : a.p.d₁*a.p.d₂ ≠ 0 := by
    intro h
    have q := a.positive
    rw [Base.R,Base.P,mul_assoc _ a.p.d₁,h,mul_zero] at q
    exact lt_irrefl _ q
  have unit := a.unit i hi
  have f := a.factor i hi j hj
  rw [(pieces f).1] at unit
  exact Bridge.quotientAfter (p:={a.p with j := a.rotation i}) (a.retain i hi) u f nz
    unit.of_mul_left_left.of_mul_left_left.of_mul_right_left

#print axioms individualPair
#print axioms same
#print axioms quotient
end Packet
end Gap287.G41.Double
