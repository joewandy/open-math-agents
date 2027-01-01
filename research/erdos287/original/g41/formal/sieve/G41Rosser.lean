import G41Price

/-! Actual decreasing lists of primes. D and z in this packet denote
logarithms of the level and endpoint. Equality fails a tested prefix. -/
noncomputable section
namespace Gap287.G41.Rosser
open Finset Real
open scoped Classical
set_option maxHeartbeats 1600000

abbrev Primes (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p
def lg (p : ℕ) : ℝ := log (p:ℝ)
def below (P : Finset ℕ) (p : ℕ) := P.filter fun q => q < p
def through (P : Finset ℕ) (z : ℝ) := P.filter fun p => lg p < z

def legal : Bool → ℝ → List ℕ → Prop
  | _, _, [] => True
  | up, D, p::l => (up = false ∨ 3 * lg p < D) ∧ legal (!up) (D-lg p) l

def front (P : Finset ℕ) (up : Bool) (D : ℝ) :=
  P.filter fun p => up = false ∨ 3 * lg p < D

def build : ℕ → Finset ℕ → Bool → ℝ → Finset (List ℕ)
  | 0, _, _, _ => {[]}
  | n+1, P, up, D => insert [] ((front P up D).biUnion fun p =>
      (build n (below P p) (!up) (D-lg p)).image (List.cons p))

def rules (P : Finset ℕ) (up : Bool) (D : ℝ) := build P.card P up D

def word (g : ℕ → ℝ) (l : List ℕ) := (-1:ℝ)^l.length * (l.map g).prod

def weight (P : Finset ℕ) (up : Bool) (D : ℝ) (g : ℕ → ℝ) :=
  ∑ l ∈ rules P up D, word g l

def survival (P : Finset ℕ) (g : ℕ → ℝ) := ∏ p ∈ P, (1-g p)

variable {n p : ℕ} {P : Finset ℕ} {up : Bool} {D : ℝ} {l : List ℕ}

theorem countBelow (hp : p ∈ P) : (below P p).card < P.card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,fun sup => ?_⟩
  exact (lt_irrefl p) (mem_filter.mp (sup hp)).2

theorem buildSpec (enough : P.card ≤ n) :
    l ∈ build n P up D ↔
      (∀ p ∈ l, p ∈ P) ∧ l.Pairwise (· > ·) ∧ legal up D l := by
  induction n generalizing P up D l with
  | zero =>
    have e := card_eq_zero.mp (by omega : P.card = 0)
    subst P
    cases l with
    | nil => simp [build,legal]
    | cons p l =>
      constructor
      · simp [build]
      exact fun h => (notMem_empty p (h.1 p List.mem_cons_self)).elim
  | succ n ih =>
    cases l with
    | nil => simp [build,legal]
    | cons p l =>
      rw [build,mem_insert,mem_biUnion,List.pairwise_cons,legal,List.forall_mem_cons]
      constructor
      · rintro (bad | ⟨q,hq,h⟩)
        · contradiction
        obtain ⟨t,ht,eq⟩ := mem_image.mp h
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        obtain ⟨hp,ok⟩ := mem_filter.mp hq
        obtain ⟨sub,ord,paid⟩ := (ih (Nat.le_of_lt_succ ((countBelow hp).trans_le enough)) (l := t)).mp ht
        exact ⟨⟨hp,fun x hx => (mem_filter.mp (sub x hx)).1⟩,
          ⟨fun x hx => (mem_filter.mp (sub x hx)).2,ord⟩,ok,paid⟩
      rintro ⟨⟨hp,sub⟩,⟨sm,ord⟩,ok,paid⟩
      refine Or.inr ⟨p,mem_filter.mpr ⟨hp,ok⟩,mem_image.mpr ⟨l,?_,rfl⟩⟩
      have h := countBelow hp
      exact (ih (by omega : (below P p).card ≤ n)).mpr
        ⟨fun x hx => mem_filter.mpr ⟨sub x hx,sm x hx⟩,ord,paid⟩

theorem ruleSpec : l ∈ rules P up D ↔
      (∀ p ∈ l, p ∈ P) ∧ l.Pairwise (· > ·) ∧ legal up D l :=
  buildSpec le_rfl

theorem unfoldRules (P : Finset ℕ) (up : Bool) (D : ℝ) :
    rules P up D = insert [] ((front P up D).biUnion fun p =>
      (rules (below P p) (!up) (D-lg p)).image (List.cons p)) := by
  have eq : rules P up D = build (P.card+1) P up D := by
    ext t
    exact ruleSpec.trans (buildSpec (Nat.le_succ _)).symm
  rw [eq,build]
  congr 1
  apply biUnion_congr rfl
  intro p hp
  have c := (countBelow (mem_filter.mp hp).1).le
  congr 1
  ext t
  exact (buildSpec c).trans ruleSpec.symm

theorem descend (P : Finset ℕ) (up : Bool) (D : ℝ) (g : ℕ → ℝ) :
    weight P up D g =
      1 - ∑ p ∈ front P up D, g p * weight (below P p) (!up) (D-lg p) g := by
  let B := fun p => (rules (below P p) (!up) (D-lg p)).image (List.cons p)
  have dis : Set.PairwiseDisjoint (↑(front P up D)) B := by
    intro p _ q _ ne
    apply disjoint_left.mpr
    intro l a b
    obtain ⟨u,_,rfl⟩ := mem_image.mp a
    obtain ⟨v,_,eq⟩ := mem_image.mp b
    exact ne (List.cons.inj eq).1.symm
  have nil : [] ∉ (front P up D).biUnion B := by simp [B]
  have step (p : ℕ) : ∑ l ∈ B p, word g l = -(g p * weight (below P p) (!up) (D-lg p) g) := by
    rw [sum_image (show Function.Injective (List.cons p) from
      fun _ _ h => (List.cons.inj h).2).injOn,weight,mul_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro l _
    simp only [word,List.length_cons,List.map_cons,List.prod_cons,pow_succ]
    ring
  rw [weight,unfoldRules,sum_insert nil,sum_biUnion dis]
  change word g [] + ∑ p ∈ front P up D, ∑ l ∈ B p, word g l = _
  simp only [step,sum_neg_distrib]
  simp [word,sub_eq_add_neg]

#print axioms countBelow
#print axioms buildSpec
#print axioms ruleSpec
#print axioms unfoldRules
#print axioms descend
end Gap287.G41.Rosser
