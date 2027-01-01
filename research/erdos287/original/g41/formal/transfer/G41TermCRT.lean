import G41Term
import G41WordPairing
import G41CRTClass

/-! Retain the CRT targets separately for each auxiliary assignment
and the two words. The marked primes follow the same partner residue. -/
noncomputable section
namespace Gap287.G41.Term
open Finset Rosser Partner
open scoped Classical
set_option maxHeartbeats 2900000

abbrev Pair := List ℕ × List ℕ

def primes (w : Pair) (J : Finset ℕ) := w.1.toFinset ∪ w.2.toFinset ∪ J

def words (a : Main.Data) (v : ℕ) (q : Request) (A : Roots.Assignment) :=
  Word.pairs (A.image Prod.fst) (S a v) (L a v q.z) q.early q.late (shortLevel a.v) (q.d*a.v)

structure Allowed (a : Main.Data) (v : ℕ) (q : Request) (J : Finset ℕ) : Prop where
  marks : ∀ p ∈ J, p.Prime ∧ Setup.Z a.b.k < p ∧ p ≠ v
  range : ∀ p ∈ J, small a.v ≤ lg p ∧ q.z*a.v ≤ lg p

variable {a : Main.Data} {v i j : ℕ} {F : Finset Roots.Assignment}
variable {c : Roots.Assignment → ℝ} {J : Finset ℕ} {q : Request} {w : Pair}
variable {A : Roots.Assignment}

theorem Allowed.empty (a : Main.Data) (v : ℕ) (q : Request) :
    Allowed a v q ∅ :=
  ⟨by simp,by simp⟩

theorem Allowed.blocks (b : Allowed a v q J) :
    Word.Blocks (S a v) (L a v q.z) J :=
  Word.actualBlocks a v _ (fun p hp => (b.marks p hp).1) b.range

theorem union (w : Pair) (A : Roots.Assignment) (J : Finset ℕ) :
    A.image Prod.fst ∪ primes w J = Word.support (A.image Prod.fst) w.1 w.2 J := by
  simp only [primes,Word.support,union_assoc]

theorem supported (b : Allowed a v q J) (ok : Roots.Valid a v i j A)
    (m : w ∈ words a v q A) :
    ∀ p ∈ A.image Prod.fst ∪ primes w J, p.Prime ∧ Setup.Z a.b.k < p ∧ p ≠ v := by
  obtain ⟨hs,hl⟩ := mem_product.mp m
  obtain ⟨hu,_⟩ := mem_filter.mp hs
  have base (p) (h : p ∈ S a v) : p.Prime ∧ Setup.Z a.b.k < p ∧ p ≠ v := by
    obtain ⟨pp,pz,pn,_⟩ := blockSpec.mp h
    exact ⟨pp,pz,pn⟩
  intro p h
  rw [Term.union] at h
  rcases mem_union.mp h with h|h
  · rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact base p (Word.projected ok h)
      · exact base p (Word.subset hu h)
    obtain ⟨pp,pz,pn,_⟩ := blockSpec.mp (Word.subset hl h)
    exact ⟨pp,pz,pn⟩
  exact b.marks _ h

theorem separated (b : Allowed a v q J) (ok : Roots.Valid a v i j A)
    (m : w ∈ words a v q A) :
    Disjoint (A.image Prod.fst) (primes w J) := by
  obtain ⟨hs,hl⟩ := mem_product.mp m
  obtain ⟨_,d⟩ := mem_filter.mp hs
  refine disjoint_left.mpr ?_
  intro p hp h
  have m := Word.projected ok hp
  rcases mem_union.mp h with h|h
  · rcases mem_union.mp h with t|t
    · exact disjoint_left.mp d hp t
    exact disjoint_left.mp b.blocks.ranges m (Word.subset hl t)
  exact disjoint_left.mp b.blocks.fresh (mem_union_left _ m) h

theorem reduced (g : Setup.Genuine a.b v) (hi : i ∈ a.test.labels)
    (hj : j ∈ a.test.labels) (ne : i ≠ j)
    (b : Allowed a v q J) (ok : Roots.Valid a v i j A) (m : w ∈ words a v q A) :
    ∃ r : ℕ, r.Coprime (CRT.modulus a.b i A (primes w J)) ∧
      ∀ x, CRT.zone a.b i j A (primes w J) x =
        Marked.classSet (CRT.modulus a.b i A (primes w J)) r x := by
  obtain ⟨r,h,_,_,d⟩ := CRT.residue g hi hj ne (fun x hx => (ok.mem x hx).2)
    (supported b ok m) (separated b ok m) ok.inj
  exact ⟨r,h,d⟩

theorem denominator (g : Setup.Genuine a.b v) (hi : i ∈ a.test.labels)
    (b : Allowed a v q J) (ok : Roots.Valid a v i j A)
    (m : w ∈ words a v q A) (X : ℝ) :
    X / ((CRT.modulus a.b i A (primes w J)).totient:ℝ) =
      X / ((Setup.F a.b i).totient:ℝ) *
        (1/((Word.modulus (A.image Prod.fst) w.1 w.2 J).totient:ℝ)) := by
  obtain ⟨hs,hl⟩ := mem_product.mp m
  obtain ⟨hu,d⟩ := mem_filter.mp hs
  have eq := CRT.denominator g hi (supported b ok m) X
  rw [Term.union] at eq
  rw [eq,Word.modulusEq b.blocks (Word.projected ok) hu hl d,
    ← Word.totientPrior (Word.supportPrimes b.blocks (Word.projected ok) hu hl)]
  rfl

def boole (P : Prop) : ℝ := if P then 1 else 0
def marks (a : Main.Data) (j : ℕ) (J : Finset ℕ) (n : ℕ) :=
  boole (∀ p ∈ J, p ∣ a.b.T j n)

theorem andValue (P Q : Prop) : boole (P ∧ Q) = boole P * boole Q := by
  by_cases h : P <;> simp [boole,h]

theorem markDivisor (b : Allowed a v q J) (m : w ∈ words a v q A)
    (y : ℕ) :
    (∀ p ∈ w.1.toFinset ∪ w.2.toFinset, p ∣ y) ↔ w.1.prod*w.2.prod ∣ y := by
  obtain ⟨hs,hl⟩ := mem_product.mp m
  have hu := (mem_filter.mp hs).1
  have pr : Primes (w.1.toFinset ∪ w.2.toFinset) := by
    intro p h
    rcases mem_union.mp h with h|h
    · exact Word.primes b.blocks.short hu _ h
    exact Word.primes b.blocks.long hl _ h
  have dj := b.blocks.ranges.mono (Word.subset hu) (Word.subset hl)
  rw [← Word.eachDivides pr,prod_union dj,← Word.product hu,← Word.product hl]

theorem factor (b : Allowed a v q J) (m : w ∈ words a v q A)
    (n : ℕ) :
    Word.sign w.1 w.2 * boole (CRT.Hits a.b j A (primes w J) n) =
      Roots.actual a A n *
        (if w.1.prod*w.2.prod ∣ a.b.T j n then Word.sign w.1 w.2 else 0) *
        marks a j J n := by
  have e : Roots.actual a A n = boole (∀ x ∈ A, x.1 ∣ a.b.T x.2 n) := by
    unfold Roots.actual boole
    split
    next h => exact prod_eq_one fun _ hx => if_pos (h _ hx)
    next h =>
      push Not at h
      obtain ⟨x,hx,t⟩ := h
      exact prod_eq_zero hx (if_neg t)
  rw [CRT.Hits,primes,forall_mem_union,markDivisor b m,e,andValue,andValue,marks]
  by_cases d : w.1.prod*w.2.prod ∣ a.b.T j n
  · rw [if_pos d,show boole (w.1.prod*w.2.prod ∣ a.b.T j n) = 1 from if_pos d]
    ring
  rw [if_neg d,show boole (w.1.prod*w.2.prod ∣ a.b.T j n) = 0 from if_neg d]
  ring

def inner (a : Main.Data) (j : ℕ) (J : Finset ℕ) (A : Roots.Assignment)
    (w : Pair) (n : ℕ) :=
  Word.sign w.1 w.2 * boole (CRT.Hits a.b j A (primes w J) n)

theorem evaluated (g : Setup.Genuine a.b v) (e : Roots.Expansion a v i j F c)
    (hj : j ∈ a.test.labels) (b : Allowed a v q J) (n : ℕ) :
    (∑ A ∈ F, c A * ∑ w ∈ words a v q A, inner a j J A w n) =
      (a.unmarked {i,j} n)^2 * marks a j J n *
        onInput (Setup.Z a.b.k) v a.v (hit (a.b.T j n)) q := by
  have h := Word.samplePairs g e hj n q.early q.late (shortLevel a.v) (q.d*a.v) q.z
  dsimp only at h
  rw [onInput,mul_right_comm _ (marks _ _ _ n),← mul_assoc _ (weight _ _ _ _) _,h,sum_mul]
  apply sum_congr rfl
  intro A _
  rw [mul_assoc,Finset.sum_mul]
  exact congrArg (c A * ·) (sum_congr rfl fun w hw => factor b hw _)

theorem mainTerm (g : Setup.Genuine a.b v) (hi : i ∈ a.test.labels)
    (b : Allowed a v q J) (e : Roots.Expansion a v i j F c)
    (X : ℝ) :
    (∑ A ∈ F, c A * ∑ w ∈ words a v q A,
      Word.sign w.1 w.2 * (X/((CRT.modulus a.b i A (primes w J)).totient:ℝ))) =
      X / ((Setup.F a.b i).totient:ℝ) * (main a v i j q * (∏ p ∈ J, Odds.prior p)) := by
  have m := Word.modelPairs e q.early q.late (shortLevel a.v) (q.d*a.v) q.z
    b.blocks.marks b.range
  change main a v i j q * (∏ p ∈ J, Odds.prior p) = _ at m
  rw [m,mul_sum]
  apply sum_congr rfl
  intro A hA
  rw [mul_left_comm _ (c A)]
  apply congrArg (c A * ·)
  rw [mul_sum]
  apply sum_congr rfl
  intro w hw
  rw [denominator g hi b (e.valid A hA) hw]
  ring

def item (a : Main.Data) (i j : ℕ) (J : Finset ℕ) (A : Roots.Assignment)
    (w : Pair) (wt : ℕ → ℝ) (x : ℝ) :=
  Word.sign w.1 w.2 * ∑ u ∈ CRT.zone a.b i j A (primes w J) x, wt u

theorem pull (g : Setup.Genuine a.b v) (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels)
    (b : Allowed a v q J) (ok : Roots.Valid a v i j A) (m : w ∈ words a v q A)
    (wt : ℕ → ℝ) :
    item a i j J A w wt (ReverseMain.right a i) - item a i j J A w wt (ReverseMain.left a i) =
    ∑ n ∈ a.test.nodes, wt (a.b.T i n) * inner a j J A w n := by
  have sub : CRT.zone a.b i j A (primes w J) (ReverseMain.left a i) ⊆
      CRT.zone a.b i j A (primes w J) (ReverseMain.right a i) := by
    have lr : ReverseMain.left a i ≤ ReverseMain.right a i :=
      (ProductReturn.interval a.b big hi).lr.le
    exact filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.floor_mono lr))
  have f := CRT.imageZone g big hi hj (fun _ hx => (ok.mem _ hx).2) (supported b ok m)
  rw [item,item,← mul_sub,← sum_sdiff_eq_sub sub,ReverseMain.left,ReverseMain.right,← f,
    sum_image (Setup.increasing a.b hi).injective.injOn,sum_filter,mul_sum]
  apply sum_congr rfl
  intro n _
  unfold inner boole
  split <;> ring

#print axioms Allowed.empty
#print axioms Allowed.blocks
#print axioms union
#print axioms supported
#print axioms separated
#print axioms reduced
#print axioms denominator
#print axioms andValue
#print axioms markDivisor
#print axioms factor
#print axioms evaluated
#print axioms mainTerm
#print axioms pull
end Gap287.G41.Term
