import G41ProductWords

/-! The two open distribution statements concern the CRT sums and only
the signed words in this table. The hypothesis does not assert moments,
proximity to an optimizer, existence of any prime pair or an exclusion. -/
noncomputable section
namespace Gap287.G41.Arithmetic
open Finset Setup
open scoped Classical
set_option maxHeartbeats 2900000

def Estimate (a : Main.Data) (v i j : ℕ) :=
  ∃ F c, Roots.Expansion a v i j F c ∧
    Term.PrimeBound a v i j F c ∧ Term.ProductBound a v i j F c

def Required (a : Main.Data) (v : ℕ) :=
  ∀ i ∈ a.test.labels, ∀ j ∈ a.test.labels, a.b.g i = a.b.g j → i ≠ j →
    Estimate a v i j

def Controlled (a : Main.Data) (v i j : ℕ)
    (F : Finset Roots.Assignment) (c : Roots.Assignment → ℝ) :=
  (∀ A ∈ F, Roots.Valid a v i j A) ∧
    ∀ A ∈ F, |c A| ≤ ((2:ℝ)^A.card)^2*(1+a.v)^(2*a.b.k)

/-- A sufficient uniform version only asks for magnitudes and support
on the exterior coefficients. They must be fixed across the inner words. -/
def Uniform (a : Main.Data) (v : ℕ) :=
  ∀ i ∈ a.test.labels, ∀ j ∈ a.test.labels, a.b.g i = a.b.g j → i ≠ j →
    ∀ F c, Controlled a v i j F c →
      Term.PrimeBound a v i j F c ∧ Term.ProductBound a v i j F c

def Target (M : ℕ) := Required (PairReturn.sample M) 1
def UniformTarget (M : ℕ) := Uniform (PairReturn.sample M) 1

def Located (M : ℕ) := ∃ z p q : ℕ, 29970*M < 80001*z ∧ z+1 ≤ M ∧
  G32.GoodPrime M p ∧ G32.GoodPrime M q ∧ p ∣ z ∧ q ∣ z+1

variable {b : Forms} {M v : ℕ}
variable (s : Genuine b v) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

theorem specialize (u : Uniform (Progression.data M s) v) :
    Required (Progression.data M s) v := by
  intro i hi j hj g ne
  obtain ⟨F,c,e⟩ := Roots.expand s big hi hj ne
  exact ⟨F,c,e,u i hi j hj g ne F c ⟨e.valid,e.bound⟩⟩

theorem transfers (small : Term.ReservedSmall (Progression.data M s) v)
    (h : Required (Progression.data M s) v) :
    PairReturn.Transfers (Progression.data M s) v := by
  constructor
  · intro i hi j hj g ne
    obtain ⟨_,_,e,p,_⟩ := h i hi j hj g ne
    exact Term.primeReturn s big hi hj e small p
  intro i hi j hj g ne
  obtain ⟨_,_,e,_,p⟩ := h j hj i hi g.symm ne.symm
  exact Term.productReturn s big hi hj e p

theorem onClass (h : Target M) : PairReturn.Required M :=
  transfers (chosenSpec 1 (Or.inl rfl)) big
    (Term.plain _ (Length.logPower _ big)) h

theorem relax (h : UniformTarget M) : Target M :=
  specialize (chosenSpec 1 (Or.inl rfl)) big h

variable (bv : BV.Input) (me : Mertens.Input)
include bv me

theorem located (small : Term.ReservedSmall (Progression.data M s) v)
    (h : Required (Progression.data M s) v) (r : PairReturn.Reserve (Progression.data M s) v) :
    Located M := by
  have m := PairReturn.inputs bv me s big (transfers s big small h) r
  obtain ⟨n,hn,_,hi,_,hj,pi,pj,z,lo,top,left,right⟩ := Forms.witness big m
  exact ⟨z,_,_,lo,top,(b.hit big hi hn pi).1,(b.hit big hj hn pj).1,left,right⟩

theorem primes (h : Target M) : Located M :=
  located (chosenSpec 1 (Or.inl rfl)) big bv me (Term.plain _ (Length.logPower _ big))
    h (PairReturn.unreserved _)

theorem gap (h : Target M) :
    (∃ z, 29970*M < 80001*z ∧ z+1 ≤ M ∧ G33.Omitted M z) ∧ G33.Safe M :=
  PairReturn.plain bv me big (onClass big h)

omit big in
theorem at8200 (h : Target (Family.maximum 8200)) :
    Located (Family.maximum 8200) ∧ G33.Safe (Family.maximum 8200) := by
  have l := (Family.current 8200).mpr (by decide)
  exact ⟨primes l bv me h,(gap l bv me h).2⟩

#print axioms specialize
#print axioms transfers
#print axioms onClass
#print axioms relax
#print axioms located
#print axioms primes
#print axioms gap
#print axioms at8200
end Gap287.G41.Arithmetic
