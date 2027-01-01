import G41ClassicalEntry
import G41CenterKernel

/-! The exact centred G41 test with the auxiliary residue chosen before
introducing either partner word or the marked primes. -/
noncomputable section
namespace Gap287.G41.Smooth
open Finset Setup
open scoped Classical
set_option maxHeartbeats 2000000

def auxMod (E : Roots.Assignment) := ∏ p ∈ E.image Prod.fst, p
def partnerMod (Y : Finset ℕ) := ∏ p ∈ Y, p
def signedRoot (b : Forms) (i j : ℕ) : ℤ := (b.h i:ℤ) - b.h j

variable {a : Main.Data} {v i j b : ℕ} {E : Roots.Assignment} {Y : Finset ℕ}

structure AuxClass (a : Main.Data) (i j : ℕ) (E : Roots.Assignment) (b : ℕ) : Prop where
  unit : b.Coprime (auxMod E)
  free : (F a.b i).Coprime (auxMod E)
  gate : ∀ n, CRT.Gate a.b i j E ∅ n ↔ n ≡ a.b.T i a.b.r [MOD F a.b i] ∧ n ≡ b [MOD auxMod E]

theorem primes_iff (x y : ℕ) (h : ∀ p ∈ Y, p.Prime) :
    (∀ p ∈ Y, x ≡ y [MOD p]) ↔ x ≡ y [MOD partnerMod Y] := by
  unfold partnerMod
  induction Y using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert p s hp ih =>
    have pp := h p (mem_insert_self ..)
    have rest : ∀ q ∈ s, q.Prime := fun q hq => h q (mem_insert_of_mem hq)
    have cop : p.Coprime (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes pp (rest _ hq)).mpr fun e => hp (e.symm ▸ hq)
    rw [prod_insert hp,← Nat.modEq_and_modEq_iff_modEq_mul cop,forall_mem_insert,ih rest]

theorem AuxClass.equivalence (u : AuxClass a i j E b) (h : ∀ p ∈ Y, p.Prime) (n : ℕ) :
    CRT.Gate a.b i j E Y n ↔ n ≡ a.b.T i a.b.r [MOD F a.b i] ∧ n ≡ b [MOD auxMod E] ∧
      ((a.b.c i*n:ℕ):ℤ) ≡ signedRoot a.b i j [ZMOD partnerMod Y] := by
  have y : (∀ p ∈ Y, a.b.c i*n + a.b.h j ≡ a.b.h i [MOD p]) ↔
      ((a.b.c i*n:ℕ):ℤ) ≡ signedRoot a.b i j [ZMOD partnerMod Y] := by
    rw [primes_iff _ _ h,← Int.natCast_modEq_iff,Int.natCast_add,signedRoot,
      Int.modEq_iff_dvd,Int.modEq_iff_dvd,sub_add_eq_sub_sub,sub_right_comm]
  rw [← and_assoc,← u.gate n,← y]
  simp [CRT.Gate,and_assoc]

variable (s : Genuine a.b v) (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels)
    (ne : i ≠ j) (ok : Roots.Valid a v i j E)
include s hi hj ne ok

theorem auxiliary : ∃ b, AuxClass a i j E b := by
  have pr : ∀ p ∈ E.image Prod.fst ∪ (∅:Finset ℕ), p.Prime ∧ Z a.b.k < p ∧ p ≠ v := by
    intro p hp
    rw [union_empty] at hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨pp,pz,pv,_⟩ := Rosser.blockSpec.mp (ok.mem x hx).1
    exact ⟨pp,pz,pv⟩
  have cop : (F a.b i).Coprime (auxMod E) := by
    refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
    obtain ⟨pp,pz,_⟩ := pr p (mem_union_left _ hp)
    exact (CRT.free s hi pp pz).2.symm
  obtain ⟨b,hb,base,gate,_⟩ := CRT.residue s hi hj ne (fun x hx => (ok.mem x hx).2)
    pr (disjoint_empty_right _) ok.inj
  simp only [CRT.modulus,union_empty] at hb gate
  refine ⟨b,(Nat.coprime_mul_iff_right.mp hb).2,cop,?_⟩
  intro n
  change ∀ u, CRT.Gate a.b i j E ∅ u ↔ u ≡ b [MOD F a.b i * auxMod E] at gate
  rw [gate,← Nat.modEq_and_modEq_iff_modEq_mul cop]
  exact and_congr ⟨fun h => h.trans base,fun h => h.trans base.symm⟩ Iff.rfl

omit ok in
theorem unitRoot {p : ℕ} (pp : p.Prime) (pz : Z a.b.k < p) :
    (a.b.c i).Coprime p ∧ (signedRoot a.b i j).natAbs.Coprime p := by
  have den := pp.coprime_iff_not_dvd.mpr
    (fun d : p ∣ a.b.c i => (CRT.free s hi pp pz).1 (d.trans (s.divisor i hi)))
  refine ⟨den.symm,Nat.Coprime.symm (pp.coprime_iff_not_dvd.mpr ?_)⟩
  intro d
  have h : a.b.h j ≡ a.b.h i [MOD p] := Nat.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr d)
  obtain ⟨r,_,spec⟩ := CRT.primeRoots s hi pp pz
  have e : 0 ≡ r j [MOD p] := ((spec j hj).2.2.1 0).mp (by simpa using h)
  have z := e.eq_of_lt_of_lt pp.pos (spec j hj).1
  have c := (spec j hj).2.1 ne.symm
  rw [← z] at c
  exact pp.ne_one (by simpa using c.gcd_eq_one)

theorem AuxClass.actual (u : AuxClass a i j E b)
    {req : Term.Request} {w : Term.Pair} (allow : Term.Allowed a v req Y)
    (word : w ∈ Term.words a v req E) :
    let T := Term.primes w Y
    Good (F a.b i) (a.b.c i) (signedRoot a.b i j) (a.b.T i a.b.r) (auxMod E) (partnerMod T) b ∧
    ∀ n, Center.test a i j E T n =
      entry (F a.b i) (a.b.c i) (signedRoot a.b i j) (a.b.T i a.b.r)
        (auxMod E) (partnerMod T) b n := by
  let T := Term.primes w Y
  have pr := Term.supported allow ok word
  have dis := Term.separated allow ok word
  have sy (p) (hp : p ∈ T) := pr p (mem_union_right _ hp)
  have cp : (F a.b i).Coprime (partnerMod T) :=
    Nat.coprime_prod_right_iff.mpr fun p hp => (CRT.free s hi (sy p hp).1 (sy p hp).2.1).2.symm
  have qt : (auxMod E).Coprime (partnerMod T) := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    exact (Nat.coprime_primes (pr p (mem_union_left _ hp)).1 (sy q hq).1).mpr fun e =>
      disjoint_left.mp dis hp (e.symm ▸ hq)
  have root (p) (hp : p ∈ T) := unitRoot s hi hj ne (sy p hp).1 (sy p hp).2.1
  have hunit := (s.reduced hi).1
  refine ⟨⟨u.free,Nat.coprime_mul_iff_left.mpr ⟨cp,qt⟩,
    Nat.coprime_prod_right_iff.mpr (fun p hp => (root p hp).1),
    Nat.coprime_prod_right_iff.mpr (fun p hp => (root p hp).2),hunit,u.unit⟩,?_⟩
  intro n
  have mod : CRT.modulus a.b i E T = F a.b i * (auxMod E * partnerMod T) := by
    rw [CRT.modulus,prod_union dis]
    rfl
  have ff : (F a.b i).Coprime (auxMod E * partnerMod T) :=
    Nat.coprime_mul_iff_right.mpr ⟨u.free,cp⟩
  have fp : 0 < F a.b i :=
    Nat.mul_pos (slopeRange a.b hi).1 ((Nat.zero_le _).trans_lt s.interval.2)
  have ft : ((F a.b i).totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr fp).ne'
  have wc : n ≡ a.b.T i a.b.r [MOD F a.b i] ∧ n.Coprime (F a.b i * (auxMod E * partnerMod T)) ↔
      n ≡ a.b.T i a.b.r [MOD F a.b i] ∧ n.Coprime (auxMod E * partnerMod T) := by
    rw [Nat.coprime_mul_iff_right]
    refine and_congr_right fun eq => and_iff_right ?_
    exact Nat.coprime_iff_gcd_eq_one.mpr (eq.gcd_eq.trans hunit.gcd_eq_one)
  have t : ((F a.b i).totient:ℝ) / ((F a.b i * (auxMod E * partnerMod T)).totient:ℝ) =
      1 / ((auxMod E * partnerMod T).totient:ℝ) := by
    rw [Nat.totient_mul ff,Nat.cast_mul,div_mul_eq_div_div,div_self ft]
  unfold Center.test entry
  rw [mod]
  exact congrArg₂ (fun x y : ℝ => x-y)
    (if_congr (u.equivalence (fun p hp => (sy p hp).1) n) rfl rfl) (if_congr wc t rfl)

#print axioms primes_iff
#print axioms auxiliary
#print axioms unitRoot
#print axioms AuxClass.actual
end Gap287.G41.Smooth
end
