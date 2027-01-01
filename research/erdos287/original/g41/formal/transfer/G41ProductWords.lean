import G41PrimeWords

/-! The switched estimate uses the full count of labelled products.
In particular the main numerator is not the endpoint. -/
noncomputable section
namespace Gap287.G41.Term
open Finset Real Rosser Switched Substitution
open scoped Classical
set_option maxHeartbeats 3100000

variable {b : Forms} {M v i j : ℕ} {a : Main.Data}
variable {F : Finset Roots.Assignment} {c : Roots.Assignment → ℝ}

def count (V : ℝ) (x : List ℕ) (n : ℕ) := ((fibre V x n).card:ℝ)
def mass (V : ℝ) (x : List ℕ) (u : ℝ) :=
  ∑ n ∈ Ioc 0 ⌊u⌋₊, count V x n

def atProduct (a : Main.Data) (v i j : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (x : List ℕ) (u : ℝ) :=
  residual a v i j F c ∅ (count a.v x) (mass a.v x) u switched

theorem massDiff (V : ℝ) (x : List ℕ) {l r : ℝ} (lp : 0 ≤ l) (lr : l ≤ r) :
    mass V x r - mass V x l = ((hits V x l r).card:ℝ) := by
  have d : Ioc (0:ℕ) ⌊r⌋₊ \ Ioc 0 ⌊l⌋₊ = Ioc ⌊l⌋₊ ⌊r⌋₊ := by
    ext n
    simp only [mem_sdiff,mem_Ioc]
    omega
  rw [mass,mass,← sum_sdiff_eq_sub (Ioc_subset_Ioc le_rfl (Nat.floor_mono lr)),
    d,← fibreSum V x lp (lp.trans lr),Nat.cast_sum]
  rfl

theorem observedProduct (a : Main.Data) (v i : ℕ) (hj : j ∈ a.test.labels)
    (x : List ℕ) :
    ReverseMain.actual a v i j x =
    a.test.w * evaluatedAt a v j i ∅ (count a.v x) switched := by
  have cut (n) (hn : n ∈ a.test.nodes) :
      (a.test.T j n:ℝ) ∈ Set.Ioc (ReverseMain.left a j) (ReverseMain.right a j) :=
    actualInterval hj hn
  rw [ReverseMain.actual,← fibreReindex _ _ _ cut,evaluatedAt,mul_sum]
  apply sum_congr rfl
  intro n _
  have empty : marks a i ∅ n = 1 := by simp [marks,boole]
  rw [empty,mul_one,show ({j,i} : Finset ℕ) = {i,j} from pair_comm j i]
  unfold ReverseMain.site ReverseMain.square count
  change a.test.w * (a.unmarked {i,j} n)^2 *
    onInput (Setup.Z a.b.k) v a.v (hit (a.b.T i n)) switched *
    ((fibre a.v x (a.b.T j n)).card:ℝ) = _
  ring

theorem commute (a : Main.Data) (v i j : ℕ) :
    Partner.reverse a v j i = Partner.reverse a v i j := by
  unfold Partner.reverse Partner.upper Partner.top Partner.W
  rw [pair_comm j i]

theorem expectedProduct (s : Setup.Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hj : j ∈ range b.k) (x : List ℕ) (i : ℕ) :
    let a := Progression.data M s
    ReverseMain.model a v i j x =
      a.test.w * (width a j (mass a.v x) * main a v j i switched) := by
  intro a
  have e := ProductReturn.interval b big hj
  have lr : ReverseMain.left a j ≤ ReverseMain.right a j := e.lr.le
  have lp : 0 ≤ ReverseMain.left a j := e.lp.le
  have z : a.test.w / ((Setup.F a.b j).totient:ℝ) = ReverseMain.density a j * scale a :=
    productScale s big hj
  have p : scale a * main a v j i switched = Partner.reverse a v j i :=
    positive ..
  rw [commute] at p
  rw [ReverseMain.model,width,massDiff _ _ lp lr,← p]
  linear_combination -((hits a.v x (ReverseMain.left a j) (ReverseMain.right a j)).card:ℝ) *
    main a v j i switched * z

theorem switchedIdentity (s : Setup.Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hi : i ∈ range b.k) (hj : j ∈ range b.k)
    (e : Roots.Expansion (Progression.data M s) v j i F c) (x : List ℕ) :
    let a := Progression.data M s
    ReverseMain.actual a v i j x - ReverseMain.model a v i j x =
      a.test.w * (atProduct a v j i F c x (ReverseMain.right a j) -
        atProduct a v j i F c x (ReverseMain.left a j)) := by
  intro a
  rw [observedProduct _ _ _ hj,expectedProduct s big hj,atProduct,atProduct,
    atEndpoints s big hj hi (Allowed.empty _ _ _) e,prod_empty,mul_one,mul_sub]

def ProductBound (a : Main.Data) (v i j : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) :=
  ∀ x ∈ negativeSet, ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
    |atProduct a v i j F c x (Setup.x a.b a.M i t)| ≤ allowance a (Setup.x a.b a.M i t)

theorem productReturn (s : Setup.Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hi : i ∈ range b.k) (hj : j ∈ range b.k)
    (e : Roots.Expansion (Progression.data M s) v j i F c)
    (h : ProductBound (Progression.data M s) v j i F c) :
    ReverseMain.Discrepancy (Progression.data M s) v i j := by
  intro x hx
  rw [switchedIdentity s big hi hj e]
  exact (lossBound s big hj (h x hx _ (Or.inl rfl)) (h x hx _ (Or.inr rfl))).1

#print axioms massDiff
#print axioms observedProduct
#print axioms commute
#print axioms expectedProduct
#print axioms switchedIdentity
#print axioms productReturn
end Gap287.G41.Term
