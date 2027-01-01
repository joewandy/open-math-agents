import G41PrimeCRT
import G41RoundReturn

/-! Real endpoint estimates in reduced classes, then their exact pullback
to the finite progression. The parameter v = 1 means no reservation. -/
noncomputable section
namespace Gap287.G41.Marked
open Finset Real Setup Length
open scoped Classical
set_option maxHeartbeats 1700000

def theta (n : ℕ) : ℝ := if n.Prime then log (n:ℝ) else 0

def moduli (v : ℕ) (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊exp (0.4995 * log x)⌋₊).filter fun q => v = 1 ∨ ¬v ∣ q

def classSet (q a : ℕ) (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun n => n ≡ a [MOD q]

def prior (wt : ℕ → ℝ) (q a : ℕ) (x : ℝ) : ℝ := ∑ n ∈ classSet q a x, wt n

def Controls (v : ℕ) (x : ℝ) (wt E : ℕ → ℝ) : Prop :=
  ∀ q ∈ moduli v x, 0 ≤ E q ∧ ∀ a : ℕ, a.Coprime q →
    |prior wt q a x - x/(q.totient:ℝ)| ≤ E q

def loss (k q : ℕ) : ℝ := (q.divisors.card:ℝ)^(2*k+1)

def allowance (x : ℝ) : ℝ := x * exp (-0.2 * (log x)^(0.1:ℝ))

def Weighted (k v : ℕ) (x : ℝ) (E : ℕ → ℝ) : Prop :=
  Controls v x theta E ∧ ∑ q ∈ moduli v x, loss k q * E q ≤ allowance x

variable {b : Forms} {i v M q a n : ℕ} {x : ℝ}

theorem memModuli :
    q ∈ moduli v x ↔ (0 < q ∧ (q:ℝ) ≤ exp (0.4995 * log x)) ∧ (v = 1 ∨ ¬v ∣ q) := by
  simp only [moduli,mem_filter,mem_Icc,Nat.le_floor_iff (exp_pos _).le]
  tauto

theorem memClass (xp : 0 ≤ x) :
    n ∈ classSet q a x ↔ (0 < n ∧ (n:ℝ) ≤ x) ∧ n ≡ a [MOD q] := by
  simp only [classSet,mem_filter,mem_Icc,Nat.le_floor_iff xp]
  tauto

theorem totalSample (s : Genuine b v) (hi : i ∈ range b.k) (M : ℕ) :
    restricted (b.sample M) (b.T i) (F b i) (b.T i b.r) = b.sample M := by
  apply filter_true_of_mem
  intro n hn
  exact (s.changed hi).mp (mem_image_of_mem _ hn) |>.1

theorem restrictImage (s : Genuine b v) (hi : i ∈ range b.k)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (div : F b i ∣ q) (eq : a ≡ b.T i b.r [MOD F b i]) :
    (restricted (b.sample M) (b.T i) q a).image (b.T i) =
      classSet q a (Setup.x b M i 2.999) \ classSet q a (Setup.x b M i 2.997) := by
  have xp := (endpoint b (show 0 < M by have := Forms.large big;omega)).le
  have l := xp.trans (endpointBounds b big hi (s := 2.997) (by norm_num) (by norm_num)).1
  have u := xp.trans (endpointBounds b big hi (s := 2.999) (by norm_num) (by norm_num)).1
  ext m
  rw [mem_sdiff,memClass u,memClass l]
  constructor
  · intro h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    obtain ⟨hn,c⟩ := mem_filter.mp hn
    obtain ⟨_,lo,top⟩ := (s.changed hi).mp (mem_image_of_mem _ hn)
    exact ⟨⟨⟨Nat.cast_pos.mp (l.trans_lt lo),top⟩,c⟩,fun z => lo.not_ge z.1.2⟩
  rintro ⟨⟨⟨mp,top⟩,c⟩,miss⟩
  have low := lt_of_not_ge (fun ge => miss ⟨⟨mp,ge⟩,c⟩)
  obtain ⟨n,hn,rfl⟩ := mem_image.mp ((s.changed hi).mpr ⟨(c.of_dvd div).trans eq,low,top⟩)
  exact mem_image.mpr ⟨n,mem_filter.mpr ⟨hn,c⟩,rfl⟩

theorem testedClass (s : Genuine b v) (hi : i ∈ range b.k)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (div : F b i ∣ q) (eq : a ≡ b.T i b.r [MOD F b i]) :
    ∑ n ∈ restricted (b.sample M) (b.T i) q a, theta (b.T i n) =
      prior theta q a (Setup.x b M i 2.999) - prior theta q a (Setup.x b M i 2.997) := by
  have le : Setup.x b M i 2.997 ≤ Setup.x b M i 2.999 := by
    unfold Setup.x X
    gcongr
    norm_num
  have sub : classSet q a (Setup.x b M i 2.997) ⊆ classSet q a (Setup.x b M i 2.999) := by
    intro n h
    obtain ⟨hn,e⟩ := mem_filter.mp h
    obtain ⟨np,nl⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨np,nl.trans (Nat.floor_mono le)⟩,e⟩
  rw [prior,prior,← sum_sdiff_eq_sub sub,← restrictImage s hi big div eq,
    sum_image (increasing b hi).injective.injOn]

theorem testedBound (s : Genuine b v) (hi : i ∈ range b.k)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (div : F b i ∣ q) (eq : a ≡ b.T i b.r [MOD F b i]) (cop : a.Coprime q)
    {L U : ℕ → ℝ}
    (first : Controls v (Setup.x b M i 2.997) theta L)
    (last : Controls v (Setup.x b M i 2.999) theta U)
    (hl : q ∈ moduli v (Setup.x b M i 2.997))
    (hu : q ∈ moduli v (Setup.x b M i 2.999)) :
    |(∑ n ∈ restricted (b.sample M) (b.T i) q a, theta (b.T i n)) -
      (Setup.x b M i 2.999 - Setup.x b M i 2.997)/(q.totient:ℝ)| ≤ U q + L q := by
  rw [testedClass s hi big div eq,sub_div,sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add ((last q hu).2 a cop) ((first q hl).2 a cop))

#print axioms memModuli
#print axioms memClass
#print axioms totalSample
#print axioms restrictImage
#print axioms testedClass
#print axioms testedBound
end Gap287.G41.Marked
