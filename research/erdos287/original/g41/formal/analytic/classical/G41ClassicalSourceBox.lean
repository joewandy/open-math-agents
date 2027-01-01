import G41ClassicalGridSum
import G41ClassicalRecombine

/-! Projected row and column alphabets for the concrete Type I sum.
The hypotheses refer only to retained tuples, with no demand for a
centred interpretation on cross-combinations that fail the tests. -/
noncomputable section
namespace Gap287.G41.Slot.Cut
open Finset Real Setup
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {m l : ℕ} (C : Cut m l)

structure Source (A : Box m l) (a : Main.Data) (i j : ℕ) (q : Pos m l → ℕ)
    (b : Roots.Assignment → ℕ) (Y : Roots.Assignment × (Pos m l → ℕ) → Finset ℕ)
    (w : ℝ) : Prop where
  lengths : Smooth.Dimensions w (auxiliary q) (C.i q) (C.c q)
  fp : 0 < F a.b i
  bp : 0 < a.b.c i
  more : 1 < a.b.c i * F a.b i * auxiliary q
  nz : Smooth.signedRoot a.b i j ≠ 0
  smallF : ((F a.b i):ℝ) ≤ Smooth.loss w
  smallB : (a.b.c i:ℝ) ≤ Smooth.loss w
  smallA : ((Smooth.signedRoot a.b i j).natAbs:ℝ) ≤ Smooth.loss w
  sizes : m ≤ 5 ∧ l ≤ 10^12
  within : ∀ t ∈ A, Within q t.2
  good : ∀ t ∈ A, Smooth.Good (F a.b i) (a.b.c i) (Smooth.signedRoot a.b i j)
    (a.b.T i a.b.r) (Smooth.auxMod t.1) (C.i t.2 * C.c t.2) (b t.1)
  test : ∀ t ∈ A, ∀ n, Center.test a i j t.1 (Y t) n =
    Smooth.entry (F a.b i) (a.b.c i) (Smooth.signedRoot a.b i j)
      (a.b.T i a.b.r) (Smooth.auxMod t.1) (C.i t.2 * C.c t.2) (b t.1) n

structure Ranks (A : Box m l) (w : ℝ) : Prop where
  aux : ∀ n : ℕ, (((A.image Prod.fst).filter fun E => Smooth.auxMod E = n).card:ℝ) ≤
    Smooth.loss w
  rows : ∀ n : ℕ, (((project A C.rows).filter fun v => C.i v = n).card:ℝ) ≤
    Smooth.loss w
  cols : ∀ n : ℕ, (((project A C.cols).filter fun u => C.c u = n).card:ℝ) ≤
    Smooth.loss w

def rect (A : Box m l) (a : Main.Data) (i j : ℕ) (q : Pos m l → ℕ)
    (b : Roots.Assignment → ℕ) (coeff : Roots.Assignment → ℂ)
    (g : Pos m l → ℕ → ℂ) :
    Smooth.Rectangle Roots.Assignment (Pos m l → ℕ) (Pos m l → ℕ) where
  f := F a.b i
  B := a.b.c i
  A := Smooth.signedRoot a.b i j
  a₀ := a.b.T i a.b.r
  d := auxiliary q
  r := C.i q
  C := C.c q
  U := A.image Prod.fst
  V := project A C.rows
  W := project A C.cols
  q := Smooth.auxMod
  i := C.i
  c := C.c
  b := b
  α _ := fee g C.rows
  β _ := fee g C.cols
  γ E := coeff E * (g .shared (Smooth.auxMod E) * g .extra 1)

variable {C} {A : Box m l} {a : Main.Data} {i j : ℕ} {q : Pos m l → ℕ}
  {b : Roots.Assignment → ℕ} {Y : Roots.Assignment × (Pos m l → ℕ) → Finset ℕ}
  {coeff : Roots.Assignment → ℂ} {g : Pos m l → ℕ → ℂ}
  {w N : ℝ} {tests : List (Test (Pos m l))}

theorem i_trim (C : Cut m l) (p : Pos m l → ℕ) : C.i (trim C.rows p) = C.i p :=
  value_trim _ _

theorem c_trim (C : Cut m l) (p : Pos m l → ℕ) : C.c (trim C.cols p) = C.c p :=
  value_trim _ _

theorem fee_sum {ι : Type} {s : Finset ι} {f : ι → ℂ}
    (bound : (s.card:ℝ) ≤ Smooth.loss w) (one : ∀ t ∈ s, ‖f t‖ ≤ 1) :
    (∑ t ∈ s, ‖f t‖) ≤ Smooth.loss w :=
  (sum_le_sum one).trans (by simpa using bound)

theorem Source.paid (s : C.Source A a i j q b Y w) (r : C.Replete A tests N)
    (rk : C.Ranks A w) (hc : ∀ E ∈ A.image Prod.fst, ‖coeff E‖ ≤ 1)
    (hg : ∀ k n, ‖g k n‖ ≤ 1) :
    (C.rect A a i j q b coeff g).Paid w := by
  refine ⟨s.lengths,s.fp,s.bp,s.more,s.nz,s.smallF,s.smallB,s.smallA,
    ?_,?_,?_,?_,?_,?_⟩
  · intro E h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    have z := (s.within t ht).auxiliary_band
    have eq : auxiliary t.2 = Smooth.auxMod t.1 := by
      rw [auxiliary,(r.coeffs t ht).1,(r.coeffs t ht).2,mul_one]
    rw [eq] at z
    exact z
  · intro v h
    obtain ⟨t,ht,rfl⟩ := mem_project.mp h
    change C.i _ ∈ Ico (C.i q) (2*C.i q)
    rw [i_trim]
    exact ((s.within t ht).ordinary s.sizes.1 s.sizes.2 C).1
  · intro u h
    obtain ⟨t,ht,rfl⟩ := mem_project.mp h
    change C.c _ ∈ Ico (C.c q) (2*C.c q)
    rw [c_trim]
    exact ((s.within t ht).ordinary s.sizes.1 s.sizes.2 C).2
  · exact fun _ _ n _ => fee_sum (rk.rows n) fun v _ => fee_le hg _ v
  · exact fun _ _ n _ => fee_sum (rk.cols n) fun u _ => fee_le hg _ u
  intro n _
  refine fee_sum (rk.aux n) fun E he => ?_
  change ‖coeff E * (g .shared (Smooth.auxMod E) * g .extra 1)‖ ≤ 1
  rw [norm_mul,norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (hc E (mem_filter.mp he).1)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hg _ _)).trans (hg _ _))

theorem Source.valid (s : C.Source A a i j q b Y w) (r : C.Replete A tests N)
    (rk : C.Ranks A w) (hc : ∀ E ∈ A.image Prod.fst, ‖coeff E‖ ≤ 1)
    (hg : ∀ k n, ‖g k n‖ ≤ 1) :
    (C.rect A a i j q b coeff g).gated.Valid w := by
  apply (s.paid r rk hc hg).recombine
  · intro E h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact ⟨(s.good t ht).fq,(s.good t ht).residue⟩
  · intro v h
    obtain ⟨t,ht,rfl⟩ := mem_project.mp h
    refine ⟨Smooth.auxMod t.1,C.c t.2,b t.1,?_⟩
    simpa only [rect,C.i_trim] using s.good t ht
  · intro u h
    obtain ⟨t,ht,rfl⟩ := mem_project.mp h
    refine ⟨Smooth.auxMod t.1,C.i t.2,b t.1,?_⟩
    simpa only [rect,C.c_trim] using s.good t ht

#print axioms Source.paid
#print axioms Source.valid
end Gap287.G41.Slot.Cut
end
