import G41SheetArithmetic

noncomputable section G41DetectModulus

/-! The scaled CRT target of an actual auxiliary assignment and any
tuple on the projected support. Every retained recombination has the
small root set and the divisor count required by both estimates at the
first Cauchy step. -/
namespace Gap287.G41.Slot.Deal
open Finset Real Roster HB HB.Dilated
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

structure Stage {m l : ℕ} (a : Main.Data) (v i j : ℕ) (x : ℝ) (A : Finset (Record m l))
    (q d b : Roots.Assignment → ℕ) : Prop where
  setup : Setup.Genuine a.b v
  hi : i ∈ a.test.labels
  hj : j ∈ a.test.labels
  ne : i ≠ j
  aligned : Aligned A q d
  valid : ∀ E ∈ A.image Prod.fst, Roots.Valid a v i j E
  cls : ∀ E ∈ A.image Prod.fst, Smooth.AuxClass a i j E (b E)
  split : ∀ E ∈ A.image Prod.fst, q E*d E = Smooth.auxMod E
  actual : ∃ n h, Original x (Setup.F a.b i) (a.b.c i) (Smooth.signedRoot a.b i j) n h A

variable {m l : ℕ} (D : Deal m l) (A : Finset (Record m l))
  (q d : Roots.Assignment → ℕ) (w : Pos m l → ℕ → ℂ) (c : Roots.Assignment → ℂ)
  (a : Main.Data) (i j : ℕ) (b : Roots.Assignment → ℕ)

def target (E : Roots.Assignment) (p : Coord m l) :=
  joined (a.b.c i) (b E) (Smooth.signedRoot a.b i j) (Smooth.auxMod E) (coreSize p)

def test (t : Record m l) (n : ℕ) := Smooth.entry (Setup.F a.b i) (a.b.c i)
  (Smooth.signedRoot a.b i j) (a.b.T i a.b.r) (Smooth.auxMod t.1) (coreSize t.2) (b t.1) n

def table := D.roster A q d w c (fun E => a.b.c i * b E) (Smooth.signedRoot a.b i j)
  (fun u t r s E => target a i j b E (D.fill q d u (t,r,s,E)))

variable {D A q d w c a i j b} {v : ℕ} {x : ℝ} {u : Coord m l} {y : Section m l}
  {p : Coord m l} {E : Roots.Assignment}
  {r : RowAt m l}
local notation "Z" => D.table A q d w c a i j b
local notation "P" => D.fill q d u y

structure Qualified (a : Main.Data) (i j : ℕ) (x : ℝ) (b : Roots.Assignment → ℕ)
    (E : Roots.Assignment) (p : Coord m l) : Prop where
  eq : whole p = Smooth.auxMod E * coreSize p
  mod : Shifts.Modulus a.b i (log x) (whole p) (target a i j b E p)
  price : ¬ Large.exceptional (log x) (whole p)
  unit : (target a i j b E p).Coprime (whole p)
  aux : target a i j b E p ≡ a.b.c i*b E [MOD Smooth.auxMod E]
  signed : (target a i j b E p:ℤ) ≡ Smooth.signedRoot a.b i j [ZMOD coreSize p]
  f : (whole p).Coprime (Setup.F a.b i)
  den : (a.b.c i).Coprime (whole p)

variable (g : Stage a v i j x A q d b)
include g in
theorem qualify (hu : u ∈ D.rows A) (hy : y ∈ D.cols A) (sf : Squarefree (whole P)) :
    Qualified a i j x b y.2.2.2 P := by
  obtain ⟨n,h,t⟩ := g.actual
  have he := (mem_product.mp (mem_product.mp (mem_product.mp hy).2).2).2
  have u₀ := g.cls _ he
  have ok := g.valid _ he
  have eq : whole P = Smooth.auxMod y.2.2.2 * coreSize P := by
    rw [whole_partner,auxiliary,fill_q,fill_d,g.split _ he]
  have fq : 0 < Setup.F a.b i :=
    Nat.mul_pos (Setup.slopeRange a.b g.hi).1 ((Nat.zero_le _).trans_lt g.setup.interval.2)
  have small₀ := small t g.aligned hu hy fq sf
  have havep : 0 < whole P := Nat.pos_of_ne_zero sf.ne_zero
  have pos : 0 < Smooth.auxMod y.2.2.2 * coreSize P := eq ▸ havep
  have cp : (Smooth.auxMod y.2.2.2).Coprime (coreSize P) :=
    Nat.coprime_of_squarefree_mul (eq ▸ sf)
  have free₀ := free t g.aligned hu hy
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left] at free₀
  have a₀ := auxFree g.setup g.hi g.hj g.ne ok
  have s₀ : (target a i j b y.2.2.2 P:ℤ) ≡ Smooth.signedRoot a.b i j [ZMOD coreSize P] :=
    joined_partner pos cp
  have e₀ : target a i j b y.2.2.2 P ≡ a.b.c i * b y.2.2.2 [MOD Smooth.auxMod y.2.2.2] :=
    joined_aux cp
  refine ⟨eq,⟨sf,Shifts.inherited havep small₀ (dvd_refl _),?_⟩,small₀,?_,e₀,s₀,?_,?_⟩
  · intro r hr
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hr
    rw [eq] at dv
    rcases pr.dvd_mul.mp dv with da | dc
    · have nz := (Nat.pos_of_ne_zero (Nat.squarefree_mul_iff.mp
        (show Squarefree (Smooth.auxMod y.2.2.2 * coreSize P) from eq ▸ sf)).2.1.ne_zero)
      obtain ⟨l,hl,t₀⟩ := auxRoot ok u₀ r (Nat.mem_primeFactors.mpr ⟨pr,da,nz.ne'⟩)
      exact ⟨l,hl,((e₀.of_dvd da).add_right _).trans t₀⟩
    exact ⟨j,g.hj,((signed_iff (w:=a) (i:=i) (j:=j)).mp s₀).of_dvd dc⟩
  · rw [eq]
    exact joined_coprime pos cp (Nat.coprime_mul_iff_left.mpr ⟨a₀,u₀.unit⟩) free₀.2
  · rw [eq]
    exact (Nat.coprime_mul_iff_right.mpr ⟨u₀.free,free₀.1.1⟩).symm
  rw [eq]
  exact Nat.coprime_mul_iff_right.mpr ⟨a₀,free₀.1.2⟩

end Gap287.G41.Slot.Deal
end G41DetectModulus
