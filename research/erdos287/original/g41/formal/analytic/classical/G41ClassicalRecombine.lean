import G41ClassicalIntervals
import G41ClassicalGated

/-! Surviving labels give the actual centred test. A different
argument verifies Good for all recombinations of projected labels.
Repeated primes across the two sides do not affect the unit tests. -/
noncomputable section
namespace Gap287.G41
open Finset
open scoped Classical
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

namespace Smooth
variable {f B a₀ q b i c q₁ q₂ i₁ c₁ b₁ b₂ : ℕ} {A : ℤ}

theorem Good.recombine (row : Good f B A a₀ q₁ (i*c₁) b₁)
    (col : Good f B A a₀ q₂ (i₁*c) b₂)
    (fixed : f.Coprime q) (unit : b.Coprime q) (cop : q.Coprime (i*c)) :
    Good f B A a₀ q (i*c) b := by
  have join {d : ℕ} (u : d.Coprime (i*c₁)) (v : d.Coprime (i₁*c)) : d.Coprime (i*c) :=
    Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.coprime_mul_iff_right.mp u).1,(Nat.coprime_mul_iff_right.mp v).2⟩
  exact ⟨fixed,Nat.coprime_mul_iff_left.mpr
      ⟨join (Nat.coprime_mul_iff_left.mp row.main).1
        (Nat.coprime_mul_iff_left.mp col.main).1,cop⟩,
    join row.den col.den,join row.num col.num,row.fixed,unit⟩

theorem Rectangle.Paid.recombine {H R T : Type} {P : Rectangle H R T} {w : ℝ}
    (p : P.Paid w)
    (aux : ∀ a ∈ P.U, P.f.Coprime (P.q a) ∧ (P.b a).Coprime (P.q a))
    (row : ∀ v ∈ P.V, ∃ q c b, Good P.f P.B P.A P.a₀ q (P.i v*c) b)
    (col : ∀ t ∈ P.W, ∃ q i b, Good P.f P.B P.A P.a₀ q (i*P.c t) b) :
    P.gated.Valid w := by
  apply p.gated
  intro a ha v hv t ht cop _
  obtain ⟨_,_,_,x⟩ := row v hv
  obtain ⟨_,_,_,y⟩ := col t ht
  exact x.recombine y (aux a ha).1 (aux a ha).2 cop

#print axioms Good.recombine
#print axioms Rectangle.Paid.recombine
end Smooth

namespace Slot
open Setup
variable {a : Main.Data} {v i j b : ℕ} {E : Roots.Assignment} {m l : ℕ}
  {p : Pos m l → ℕ} {s : List ℕ} {r : Term.Request}

theorem partner (g : Genuine a.b v) (hi : i ∈ a.test.labels) (ok : Roots.Valid a v i j E)
    (nd : (primes p).Nodup) (allow : Term.Allowed a v r (primes p).toFinset)
    (hw : (s,late p) ∈ Term.words a v r E) (short : p .short = s.prod) :
    Smooth.partnerMod (Term.primes (s,late p) (primes p).toFinset) =
      p .short * (late p).prod * (primes p).prod := by
  have eq := (measure g hi ok nd allow hw).1
  rw [CRT.modulus,prod_union (Term.separated allow ok hw)] at eq
  have fp : 0 < F a.b i :=
    Nat.mul_pos (slopeRange a.b hi).1 ((Nat.zero_le _).trans_lt g.interval.2)
  have ap : 0 < Smooth.auxMod E := (of_root ok le_rfl).pos
  rw [short]
  apply Nat.eq_of_mul_eq_mul_left ap
  apply Nat.eq_of_mul_eq_mul_left fp
  simpa only [Smooth.auxMod,Smooth.partnerMod,mul_assoc] using eq

theorem Cut.test (C : Cut m l) (g : Genuine a.b v) (hi : i ∈ a.test.labels)
    (hj : j ∈ a.test.labels) (ne : i ≠ j) (ok : Roots.Valid a v i j E)
    (u : Smooth.AuxClass a i j E b) (nd : (primes p).Nodup)
    (allow : Term.Allowed a v r (primes p).toFinset)
    (hw : (s,late p) ∈ Term.words a v r E) (short : p .short = s.prod) :
    Smooth.Good (F a.b i) (a.b.c i) (Smooth.signedRoot a.b i j) (a.b.T i a.b.r)
      (Smooth.auxMod E) (C.i p * C.c p) b ∧
    ∀ n, Center.test a i j E (Term.primes (s,late p) (primes p).toFinset) n =
      Smooth.entry (F a.b i) (a.b.c i) (Smooth.signedRoot a.b i j) (a.b.T i a.b.r)
        (Smooth.auxMod E) (C.i p * C.c p) b n := by
  rw [C.product,← partner g hi ok nd allow hw short]
  exact Smooth.AuxClass.actual g hi hj ne ok u allow hw

theorem Deal.partner (D : Deal m l) (g : Genuine a.b v) (hi : i ∈ a.test.labels)
    (ok : Roots.Valid a v i j E)
    (nd : (primes p).Nodup) (allow : Term.Allowed a v r (primes p).toFinset)
    (hw : (s,late p) ∈ Term.words a v r E) (short : p .short = s.prod) :
    Smooth.partnerMod (Term.primes (s,late p) (primes p).toFinset) =
      value p D.common * (p .short * value p D.other) := by
  rw [Slot.partner g hi ok nd allow hw short,mul_left_comm (value p D.common),D.product,mul_assoc]

#print axioms partner
#print axioms Cut.test
#print axioms Deal.partner
end Slot
end Gap287.G41
end
