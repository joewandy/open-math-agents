import G41ClassicalKept

/-! Assign a single auxiliary residue for each assignment before
projecting the two sides. Use one retained tuple to certify the
nominal lengths of the whole nonempty box. -/
noncomputable section
namespace Gap287.G41.Slot.Cut
open Finset Real Setup Large
open scoped Classical
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false

variable {m l i j v : ℕ} {a : Main.Data} {A : Box m l} {C : Cut m l} {x N : ℝ}
  {tests : List (Test (Pos m l))} {q : Pos m l → ℕ} {coeff : Roots.Assignment → ℂ}

theorem Replete.source (r : C.Replete A tests N)
    (g : Genuine a.b v) (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (ne : i ≠ j)
    (height : Marked.Height a.b.k (log x)) (vw : a.v ≤ log x)
    (hm : m ≤ 5) (hl : l ≤ 10^12)
    (place : C.Placed (log x) q) (within : ∀ t ∈ A, Within q t.2)
    (s : Roots.Assignment × (Pos m l → ℕ) → List ℕ)
    (words : ∀ t ∈ A, Kept a v i j x t (s t))
    (nonempty : A.Nonempty) :
    ∃ b, C.Source A a i j q b
      (fun t => Term.primes (s t,late t.2) (primes t.2).toFinset) (log x) := by
  have room := room_data height
  have e (E : Roots.Assignment) : ∃ b, Roots.Valid a v i j E → Smooth.AuxClass a i j E b := by
    by_cases ok : Roots.Valid a v i j E
    · obtain ⟨b,h⟩ := Smooth.auxiliary g hi hj ne ok
      exact ⟨b,fun _ => h⟩
    exact ⟨0,fun h => (ok h).elim⟩
  let b := fun E => Classical.choose (e E)
  have each (t) (ht : t ∈ A) :
      Smooth.Good (F a.b i) (a.b.c i) (Smooth.signedRoot a.b i j)
        (a.b.T i a.b.r) (Smooth.auxMod t.1) (C.i t.2 * C.c t.2) (b t.1) ∧
      ∀ n, Center.test a i j t.1 (Term.primes (s t,late t.2) (primes t.2).toFinset) n =
        Smooth.entry (F a.b i) (a.b.c i) (Smooth.signedRoot a.b i j)
          (a.b.T i a.b.r) (Smooth.auxMod t.1) (C.i t.2 * C.c t.2) (b t.1) n := by
    obtain ⟨ok,nd,sh,⟨_,allow,word⟩,_⟩ := words t ht
    exact C.test g hi hj ne ok (Classical.choose_spec (e t.1) ok) nd allow word sh
  obtain ⟨t,ht⟩ := nonempty
  have eq : auxiliary t.2 = Smooth.auxMod t.1 := by
    rw [auxiliary,(r.coeffs t ht).1,(r.coeffs t ht).2,mul_one]
  have dim := place.dimensions
    ((words t ht).scope g big hi room vw hm hl (within t ht) eq)
  obtain ⟨fp,_,fh,bh⟩ := form_sizes g big hi room vw
  obtain ⟨ap,ab⟩ := signed_range g hi hj ne
  have bb : 1 < a.b.c i := lt_of_le_of_lt ap ab
  have more := bb.trans_le ((Nat.le_mul_of_pos_right _ fp).trans
    (Nat.le_mul_of_pos_right _ dim.dp))
  exact ⟨b,dim,fp,a.b.cp i hi,more,Int.natAbs_pos.mp ap,fh,bh,
    (Nat.cast_le.mpr ab.le).trans bh,⟨hm,hl⟩,within,
    fun z hz => (each z hz).1,fun z hz => (each z hz).2⟩

#print axioms Replete.source
end Gap287.G41.Slot.Cut
end
