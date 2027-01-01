import G41RootDefs
import G41MarkRange

/-! Exact transformed classes for root assignments and partner hits.
The upper and lower sample cutoffs are used before any disjointness or
injectivity test on the moving conditions. -/
noncomputable section
namespace Gap287.G41.CRT
open Finset Setup Roots
open scoped Classical
set_option maxHeartbeats 1800000

def Gate (b : Forms) (i j : ℕ) (A : Assignment) (Y : Finset ℕ) (u : ℕ) : Prop :=
  u ≡ b.T i b.r [MOD F b i] ∧
  (∀ x ∈ A, b.c i*u + b.h x.2 ≡ b.h i [MOD x.1]) ∧
  (∀ p ∈ Y, b.c i*u + b.h j ≡ b.h i [MOD p])

def zone (b : Forms) (i j : ℕ) (A : Assignment) (Y : Finset ℕ) (t : ℝ) :=
  (Icc 1 ⌊t⌋₊).filter (Gate b i j A Y)

def Hits (b : Forms) (j : ℕ) (A : Assignment) (Y : Finset ℕ) (n : ℕ) : Prop :=
  (∀ x ∈ A, x.1 ∣ b.T x.2 n) ∧ (∀ p ∈ Y, p ∣ b.T j n)

def modulus (b : Forms) (i : ℕ) (A : Assignment) (Y : Finset ℕ) :=
  F b i * ∏ p ∈ A.image Prod.fst ∪ Y, p

variable {b : Forms} {i j v p M n u : ℕ} {A : Assignment} {Y : Finset ℕ} {t : ℝ}

theorem memZone (ht : 0 ≤ t) :
    u ∈ zone b i j A Y t ↔ (0 < u ∧ (u:ℝ) ≤ t) ∧ Gate b i j A Y u := by
  simp only [zone,mem_filter,mem_Icc,Nat.le_floor_iff ht]
  tauto

theorem free (s : Genuine b v) (hi : i ∈ range b.k)
    (pp : p.Prime) (cut : Z b.k < p) :
    ¬ p ∣ b.D ∧ p.Coprime (F b i) := by
  have nw : ¬ p ∣ b.W := by
    rw [s.wheel,onWheel pp]
    exact fun m => cut.not_ge (mem_Icc.mp (mem_filter.mp m).1).2
  have nd : ¬ p ∣ b.D := fun d => nw (s.fixed pp d).1
  exact ⟨nd,Marked.fixedFree hi pp (pp.coprime_iff_not_dvd.mpr nw) nd⟩

/-- At a moving prime the affine congruence characterizes the unique
transformed root on all arguments. Distinct labels have distinct roots. -/
theorem primeRoots (s : Genuine b v) (hi : i ∈ range b.k)
    (pp : p.Prime) (cut : Z b.k < p) :
    ∃ r : ℕ → ℕ, Set.InjOn r (↑(range b.k)) ∧ ∀ l ∈ range b.k,
      r l < p ∧ (l ≠ i → (r l).Coprime p) ∧
      (∀ u, b.c i*u + b.h l ≡ b.h i [MOD p] ↔ u ≡ r l [MOD p]) ∧
      (∀ n, p ∣ b.T l n ↔ b.T i n ≡ r l [MOD p]) := by
  have nd := (free s hi pp cut).1
  have cp := pp.coprime_iff_not_dvd.mpr (fun d => nd (d.trans (s.divisor i hi)))
  obtain ⟨r,inj,_,spec⟩ := s.roots pp nd hi
  refine ⟨r,inj,?_⟩
  intro l hl
  obtain ⟨lt,nz,eq,hit⟩ := spec l (mem_range.mp hl)
  refine ⟨lt,?_,?_,hit⟩
  · intro ne
    rw [Nat.coprime_comm]
    exact pp.coprime_iff_not_dvd.mpr fun d =>
      lt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero (nz ne)) d)
  · intro u
    exact ⟨fun a => Nat.ModEq.cancel_left_of_coprime cp.gcd_eq_one
      (Nat.ModEq.add_right_cancel' _ (a.trans eq.symm)),
      fun a => ((a.mul_left _).add_right _).trans eq⟩

variable (s : Genuine b v) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
variable (hi : i ∈ range b.k) (hj : j ∈ range b.k)
variable (labs : ∀ x ∈ A, x.2 ∈ range b.k \ {i,j})
variable (pr : ∀ p ∈ A.image Prod.fst ∪ Y, p.Prime ∧ Z b.k < p ∧ p ≠ v)
include s hi hj labs pr

private lemma targetsIff (n : ℕ) :
    ((∀ x ∈ A, b.c i*b.T i n + b.h x.2 ≡ b.h i [MOD x.1]) ∧
      (∀ p ∈ Y, b.c i*b.T i n + b.h j ≡ b.h i [MOD p])) ↔ Hits b j A Y n := by
  have eq (p) (hp : p ∈ A.image Prod.fst ∪ Y) (l) (hl : l ∈ range b.k) :
      b.c i*b.T i n + b.h l ≡ b.h i [MOD p] ↔ p ∣ b.T l n := by
    obtain ⟨_,_,spec⟩ := primeRoots s hi (pr p hp).1 (pr p hp).2.1
    exact ((spec l hl).2.2.1 _).trans ((spec l hl).2.2.2 n).symm
  have a (x) (hx : x ∈ A) := eq x.1 (mem_union_left _ (mem_image_of_mem _ hx))
    x.2 (mem_sdiff.mp (labs x hx)).1
  have y (p) (hp : p ∈ Y) := eq p (mem_union_right _ hp) j hj
  exact ⟨fun h => ⟨fun x hx => (a x hx).mp (h.1 x hx),fun p hp => (y p hp).mp (h.2 p hp)⟩,
    fun h => ⟨fun x hx => (a x hx).mpr (h.1 x hx),fun p hp => (y p hp).mpr (h.2 p hp)⟩⟩

theorem gateIff (n : ℕ) :
    Gate b i j A Y (b.T i n) ↔
      b.T i n ≡ b.T i b.r [MOD F b i] ∧ Hits b j A Y n :=
  and_congr_right fun _ => targetsIff s hi hj labs pr n

theorem sampleGate (hn : n ∈ b.sample M) :
    Gate b i j A Y (b.T i n) ↔ Hits b j A Y n := by
  rw [gateIff s hi hj labs pr]
  exact and_iff_right ((s.changed hi).mp (mem_image_of_mem _ hn)).1

private lemma noTargets (clash : ¬ Disjoint (A.image Prod.fst) Y) (u : ℕ) :
    ¬ ((∀ x ∈ A, b.c i*u + b.h x.2 ≡ b.h i [MOD x.1]) ∧
      (∀ p ∈ Y, b.c i*u + b.h j ≡ b.h i [MOD p])) := by
  intro h
  apply clash
  refine disjoint_left.mpr ?_
  intro p hp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  have hq := pr x.1 (mem_union_right _ hy)
  obtain ⟨r,inj,spec⟩ := primeRoots s hi hq.1 hq.2.1
  obtain ⟨hl,miss⟩ := mem_sdiff.mp (labs x hx)
  have a := spec x.2 hl
  have c := spec j hj
  have eq := ((a.2.2.1 u).mp (h.1 x hx)).symm.trans ((c.2.2.1 u).mp (h.2 _ hy))
  have e : x.2 = j := inj hl hj (eq.eq_of_lt_of_lt a.1 c.1)
  exact miss (by simp [e])

theorem noGate (clash : ¬ Disjoint (A.image Prod.fst) Y) (u : ℕ) :
    ¬ Gate b i j A Y u :=
  fun h => noTargets s hi hj labs pr clash u h.2

theorem noHits (clash : ¬ Disjoint (A.image Prod.fst) Y) (n : ℕ) :
    ¬ Hits b j A Y n :=
  fun h => noTargets s hi hj labs pr clash (b.T i n)
    ((targetsIff s hi hj labs pr n).mpr h)

theorem zoneEmpty (clash : ¬ Disjoint (A.image Prod.fst) Y) (t : ℝ) :
    zone b i j A Y t = ∅ := by
  apply eq_empty_of_forall_notMem
  exact fun u m => noGate s hi hj labs pr clash u (mem_filter.mp m).2

include big in
theorem imageZone :
    ((b.sample M).filter (Hits b j A Y)).image (b.T i) =
      zone b i j A Y (x b M i 2.999) \ zone b i j A Y (x b M i 2.997) := by
  have xp := (Length.endpoint b (show 0 < M by have := Forms.large big; omega)).le
  have l := xp.trans (endpointBounds b big hi (s := 2.997) (by norm_num) (by norm_num)).1
  have r := xp.trans (endpointBounds b big hi (s := 2.999) (by norm_num) (by norm_num)).1
  ext u
  rw [mem_sdiff,memZone r,memZone l]
  constructor
  · intro a
    obtain ⟨n,m,rfl⟩ := mem_image.mp a
    obtain ⟨hn,hit⟩ := mem_filter.mp m
    have gate := (sampleGate s hi hj labs pr hn).mpr hit
    obtain ⟨_,lo,up⟩ := (s.changed hi).mp (mem_image_of_mem _ hn)
    exact ⟨⟨⟨Nat.cast_pos.mp (l.trans_lt lo),up⟩,gate⟩,fun bad => lo.not_ge bad.1.2⟩
  rintro ⟨⟨⟨pos,up⟩,gate⟩,miss⟩
  have lo := lt_of_not_ge (fun bad => miss ⟨⟨pos,bad⟩,gate⟩)
  obtain ⟨n,hn,rfl⟩ := mem_image.mp ((s.changed hi).mpr ⟨gate.1,lo,up⟩)
  exact mem_image.mpr ⟨n,mem_filter.mpr ⟨hn,(sampleGate s hi hj labs pr hn).mp gate⟩,rfl⟩

#print axioms memZone
#print axioms free
#print axioms primeRoots
#print axioms gateIff
#print axioms sampleGate
#print axioms noGate
#print axioms noHits
#print axioms zoneEmpty
#print axioms imageZone
end Gap287.G41.CRT
