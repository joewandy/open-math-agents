import G41HBJoined
import G41HBDilation
import G41DoubleReal

/-! Replace each centred arithmetic test by the exact centred column
atom on the prescribed product class. The moving modulus here excludes
the fixed class modulus. The two components may be regrouped between
the slots of the atom. -/
noncomputable section
namespace Gap287.G41.HB.Dilated
open Finset Real Setup
open scoped Classical
set_option maxHeartbeats 2400000

variable {B b q t F a₀ m n v i j M U N : ℕ} {α : ℤ} {w : Main.Data}
  {E : Roots.Assignment} {Y : Finset ℕ} {x : ℝ}

theorem good_free (h : Smooth.Good F B α a₀ q t b) (denq : B.Coprime q) :
    B.Coprime (q*t) :=
  Nat.coprime_mul_iff_right.mpr ⟨denq,h.den⟩

theorem good_joined (h : Smooth.Good F B α a₀ q t b) (denq : B.Coprime q)
    (pos : 0 < q*t) : (joined B b α q t).Coprime (q*t) :=
  joined_coprime pos (Nat.coprime_mul_iff_left.mp h.main).2
    (Nat.coprime_mul_iff_left.mpr ⟨denq,h.residue⟩) h.num

theorem entry_eq (a : Double.Atom) (aq : a.q = q*t)
    (ac : a.c = joined B b α q t) (hq : q.Coprime t) (free : B.Coprime (q*t))
    (fixed : m*n ≡ a₀ [MOD F]) :
    Smooth.entry F B α a₀ q t b (m*n) = Double.unitTest a (B*m*n) := by
  have pos : 0 < q*t := aq ▸ a.qp
  rw [entryFormula pos hq free fixed]
  simp only [Double.unitTest,aq,ac,Nat.mul_assoc]

theorem entry_matches (a : Double.Atom) (aq : a.q = q*t)
    (ac : a.c = joined B b α q t) (hq : q.Coprime t) (free : B.Coprime (q*t))
    {r : ZMod F} (e : Matches x B M U N (a₀:ZMod F) r m n) :
    Smooth.entry F B α a₀ q t b (m*n) = Double.unitTest a (B*m*n) :=
  entry_eq a aq ac hq free ((ZMod.natCast_eq_natCast_iff _ _ _).mp e.prod)

theorem auxFree (s : Genuine w.b v) (hi : i ∈ w.test.labels)
    (hj : j ∈ w.test.labels) (ne : i ≠ j) (ok : Roots.Valid w v i j E) :
    (w.b.c i).Coprime (Smooth.auxMod E) := by
  refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hp
  exact (Smooth.unitRoot s hi hj ne (ok.pr l hl)
    (Rosser.blockSpec.mp (ok.mem l hl).1).2.1).1

theorem joined_modulus (hj : j ∈ w.test.labels) (ok : Roots.Valid w v i j E)
    (u : Smooth.AuxClass w i j E b) (pr : ∀ p ∈ Y, p.Prime)
    (main : CRT.modulus w.b i E Y ∈ Large.mainRange x)
    (hq : (Smooth.auxMod E).Coprime (Smooth.partnerMod Y)) :
    Shifts.Modulus w.b i (log x) (Smooth.auxMod E*Smooth.partnerMod Y)
      (joined (w.b.c i) b (Smooth.signedRoot w.b i j) (Smooth.auxMod E) (Smooth.partnerMod Y)) := by
  have dis : Disjoint (E.image Prod.fst) Y := by
    apply disjoint_left.mpr
    intro p hp hy
    have a : p ∣ Smooth.auxMod E := dvd_prod_of_mem (fun p => p) hp
    have y : p ∣ Smooth.partnerMod Y := dvd_prod_of_mem (fun p => p) hy
    have contra := ((hq.of_dvd_left a).of_dvd_right y).gcd_eq_one
    exact (pr p hy).ne_one (by simpa using contra)
  have eq : Smooth.auxMod E*Smooth.partnerMod Y = ∏ p ∈ E.image Prod.fst ∪ Y, p :=
    (prod_union dis).symm
  have pos : 0 < Smooth.auxMod E*Smooth.partnerMod Y := by
    rw [eq]
    refine prod_pos fun p hp => ?_
    rcases mem_union.mp hp with he|hy
    · obtain ⟨l,hl,rfl⟩ := mem_image.mp he
      exact (ok.pr l hl).pos
    exact (pr p hy).pos
  apply Shifts.Modulus.ofValid hj ok pr main (dvd_of_eq eq)
  · intro l hl _
    have d : l.1 ∣ Smooth.auxMod E :=
      dvd_prod_of_mem (fun p => p) (mem_image_of_mem Prod.fst hl)
    exact (((joined_aux hq).of_dvd d).add_right _).trans (auxAt u hl)
  intro p hp _
  have d : p ∣ Smooth.partnerMod Y := dvd_prod_of_mem (fun p => p) hp
  exact ((signed_iff (w:=w) (i:=i) (j:=j)).mp (joined_partner pos hq)).of_dvd d

variable {req : Term.Request} {L : Term.Pair}

theorem actual_entry (s : Genuine w.b v) (hi : i ∈ w.test.labels)
    (hj : j ∈ w.test.labels) (ne : i ≠ j) (ok : Roots.Valid w v i j E)
    (u : Smooth.AuxClass w i j E b) (allow : Term.Allowed w v req Y)
    (word : L ∈ Term.words w v req E)
    (a : Double.Atom) (aq : a.q = Smooth.auxMod E * Smooth.partnerMod (Term.primes L Y))
    (ac : a.c = joined (w.b.c i) b (Smooth.signedRoot w.b i j)
      (Smooth.auxMod E) (Smooth.partnerMod (Term.primes L Y)))
    (fixed : m*n ≡ w.b.T i w.b.r [MOD Setup.F w.b i]) :
    Center.test w i j E (Term.primes L Y) (m*n) = Double.unitTest a (w.b.c i*m*n) := by
  obtain ⟨good,eq⟩ := Smooth.AuxClass.actual s hi hj ne ok u allow word
  rw [eq]
  exact entry_eq a aq ac (Nat.coprime_mul_iff_left.mp good.main).2
    (good_free good (auxFree s hi hj ne ok)) fixed

theorem actual_modulus (s : Genuine w.b v) (hi : i ∈ w.test.labels)
    (hj : j ∈ w.test.labels) (ne : i ≠ j) (ok : Roots.Valid w v i j E)
    (u : Smooth.AuxClass w i j E b) (allow : Term.Allowed w v req Y)
    (word : L ∈ Term.words w v req E)
    (a : Double.Atom) (aq : a.q = Smooth.auxMod E * Smooth.partnerMod (Term.primes L Y))
    (ac : a.c = joined (w.b.c i) b (Smooth.signedRoot w.b i j)
      (Smooth.auxMod E) (Smooth.partnerMod (Term.primes L Y)))
    (main : CRT.modulus w.b i E (Term.primes L Y) ∈ Large.mainRange x) :
    Shifts.Modulus w.b i (log x) a.q a.c := by
  have good := (Smooth.AuxClass.actual s hi hj ne ok u allow word).1
  rw [aq,ac]
  exact joined_modulus hj ok u (fun p hp =>
    (Term.supported allow ok word p (mem_union_right _ hp)).1)
    main (Nat.coprime_mul_iff_left.mp good.main).2

#print axioms good_free
#print axioms good_joined
#print axioms entry_eq
#print axioms entry_matches
#print axioms auxFree
#print axioms joined_modulus
#print axioms actual_entry
#print axioms actual_modulus
end Gap287.G41.HB.Dilated
end
