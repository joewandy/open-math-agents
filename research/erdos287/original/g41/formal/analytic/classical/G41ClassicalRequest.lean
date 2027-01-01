import G41ClassicalWords
import G41ClassicalException
import G41ClassicalAuxiliary

/-! Exact membership in the retained range, on fixed auxiliary and
short-word classes and on the coordinate supports. -/
noncomputable section
namespace Gap287.G41.Slot
open Finset Real Rosser Large
open scoped Classical
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

variable {m l i j v : ℕ} {a : Main.Data} {b z x : ℝ} {early u adapt neg : Bool}
  {s : List ℕ} {p : Pos m l → ℕ} {A : Roots.Assignment}

theorem coprime_disjoint (ok : Roots.Valid a v i j A)
    (hs : s ∈ rules (Partner.S a v) early (shortLevel a.v))
    (h : (Smooth.auxMod A).Coprime s.prod) : Disjoint (A.image Prod.fst) s.toFinset := by
  rw [Smooth.auxMod,Nat.coprime_prod_left_iff] at h
  refine disjoint_left.mpr fun q hq hr => ?_
  have g := h q hq
  rw [show s.prod = ∏ t ∈ s.toFinset, t by
    simpa using (List.prod_toFinset (fun n : ℕ => n) (Word.unique hs)).symm,
    Nat.coprime_prod_right_iff] at g
  have pr := (blockSpec.mp (Word.projected ok hq)).1
  exact (Nat.coprime_primes pr pr).mp (g q hr) rfl

def accepted (a : Main.Data) (v i : ℕ) (A : Roots.Assignment) (s : List ℕ)
    (x b z : ℝ) (early u adapt neg : Bool) (p : Pos m l → ℕ) : Prop :=
  (primes p).Nodup ∧ (neg = true → 2*directEnd ≤ level a.v b p) ∧
  (s,late p) ∈ Term.words a v (request a.v b z early u adapt p) A ∧
  CRT.modulus a.b i A (Term.primes (s,late p) (primes p).toFinset) ∈ mainRange x

theorem selection (g : Setup.Genuine a.b v) (hi : i ∈ a.test.labels)
    (ok : Roots.Valid a v i j A) (vp : 0 < a.v) (hp : ∀ k, 0 < p k)
    (allow : Term.Allowed a v (request a.v b z early u adapt p) (primes p).toFinset)
    (up : adapt = true → u = true)
    (aux : p .shared*p .extra = Smooth.auxMod A) (sh : p .short = s.prod)
    (hs : s ∈ rules (Partner.S a v) early (shortLevel a.v))
    (cop : (Smooth.auxMod A).Coprime s.prod)
    (sub : ∀ r, p (.long r) ∈ Partner.L a v z) :
    accepted a v i A s x b z early u adapt neg p ↔
      Holds (gate m l (Setup.F a.b i) x a.v b u neg) p ∧
        cheap x (Setup.F a.b i) A.card s.length m l := by
  have hf : 0 < Setup.F a.b i :=
    Nat.mul_pos (Setup.slopeRange a.b hi).1 ((Nat.zero_le _).trans_lt g.interval.2)
  rw [gate_spec p hp hf vp]
  have words := words_spec (s:=s) (b:=b) (early:=early) vp A up sub
  constructor
  · rintro ⟨nd,gu,hw,mem⟩
    obtain ⟨_,ord,leg⟩ := words.mp hw
    obtain ⟨lo,high,good⟩ := (actual_range g hi ok p x nd allow hw aux sh rfl).mp mem
    exact ⟨⟨nd,ord,leg,gu,lo,high⟩,good⟩
  rintro ⟨⟨nd,ord,leg,gu,lo,high⟩,good⟩
  have hw := words.mpr ⟨⟨hs,coprime_disjoint ok hs cop⟩,ord,leg⟩
  exact ⟨nd,gu,hw,(actual_range g hi ok p x nd allow hw aux sh rfl).mpr ⟨lo,high,good⟩⟩

theorem allow_direct {r : Cells.Row} {y : List ℕ}
    (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (sv : Term.ReservedSmall a v) (hr : r ∈ Cells.signedRows)
    (hy : y ∈ Price.pieces r.bins) (ht : primes p ∈ LogSwap.lists a.v y) :
    Term.Allowed a v (request a.v b directEnd early u adapt p) (primes p).toFinset :=
  Term.allowed big sv hr hy ht (top_le _ _ _)

theorem switched (a : Main.Data) (p : Pos 0 l → ℕ) :
    request a.v reverseLevel reverseEnd true true false p = Term.switched ∧
    primes p = [] := by
  simp [request,top,level,mass,primes,marks,Term.switched,Term.up]

theorem allow_switch (a : Main.Data) (v : ℕ) (p : Pos 0 l → ℕ) :
    Term.Allowed a v (request a.v reverseLevel reverseEnd true true false p)
      (primes p).toFinset := by
  rw [(switched a p).2,List.toFinset_nil]
  exact Term.Allowed.empty ..

#print axioms selection
#print axioms allow_direct
#print axioms allow_switch
end Gap287.G41.Slot
end
