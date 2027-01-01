import G41SheetCertificate

noncomputable section G41DetectSeparation

/-! Exact expansion on the rectangular support. The product-size and
order tests return only after summing the separated coefficients.
The squarefree restriction stays on every intermediate summand. -/
namespace Gap287.G41.Slot.Deal
open Finset Roster HB HB.Dilated
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000

structure Closed {m l : ℕ} (A : Finset (Record m l)) (q d : Roots.Assignment → ℕ)
    (tests : List (Test (Pos m l))) (N₀ : ℝ) : Prop where
  large : 10^30 ≤ N₀
  bounded : Bounded tests N₀
  coords : ∀ t ∈ A, ∀ k, 1 ≤ t.2 k ∧ (t.2 k : ℝ) ≤ N₀
  free : ∀ t ∈ A, Squarefree (whole t.2)
  all : ∀ E ∈ A.image Prod.fst, ∀ p : Coord m l, p .shared = q E → p .extra = d E →
    (∀ k, ∃ t ∈ A, p k = t.2 k) →
    ((E,p) ∈ A ↔ Holds tests p ∧ (Smooth.auxMod E).Coprime (coreSize p))

variable {m l : ℕ} {D : Deal m l} {A : Finset (Record m l)} {q d : Roots.Assignment → ℕ}
  {w : Pos m l → ℕ → ℂ} {c : Roots.Assignment → ℂ} {a : Main.Data}
  {i j : ℕ} {b : Roots.Assignment → ℕ} {v : ℕ} {x N₀ : ℝ}
  {u : Coord m l} {y : Section m l} {tests : List (Test (Pos m l))}
  (g : Stage a v i j x A q d b) (h : Closed A q d tests N₀)
local notation "T" => D.fill q d u y
local notation "Z" => D.table A q d w c a i j b

include g h in
theorem recover_membership (hu : u ∈ D.rows A) (hy : y ∈ D.cols A) :
    (y.2.2.2,T) ∈ A ↔ Holds tests T ∧ Squarefree (whole T) := by
  have he := (mem_product.mp (mem_product.mp (mem_product.mp hy).2).2).2
  have iff₀ := h.all y.2.2.2 he T (D.fill_q ..) (D.fill_d ..) (origin g.aligned hu hy)
  refine ⟨fun k => ⟨(iff₀.mp k).1,h.free _ k⟩,fun k => iff₀.mpr ⟨k.1,?_⟩⟩
  have a₀ := k.2
  rw [whole_partner,auxiliary,fill_q,fill_d,g.split _ he] at a₀
  exact Nat.coprime_of_squarefree_mul a₀

def sumAt (D : Deal m l) (A : Finset (Record m l)) (q d : Roots.Assignment → ℕ)
    (w : Pos m l → ℕ → ℂ) (c : Roots.Assignment → ℂ) (a : Main.Data)
    (i j : ℕ) (b : Roots.Assignment → ℕ) (n : ℕ) :=
  ∑ u ∈ D.rows A, ∑ y ∈ D.cols A, if Squarefree (whole (D.fill q d u y)) then
    (∏ k, w k (D.fill q d u y k))*c y.2.2.2*(test a i j b (y.2.2.2,D.fill q d u y) n:ℂ)
    else 0

variable (D w c)
theorem realize {M N : ℕ} (fixed : M*N ≡ a.b.T i a.b.r [MOD Setup.F a.b i]) :
    (piece g D w c).f.labelled (piece g D w c).fixedWeight (a.b.c i*M*N) =
      D.sumAt A q d w c a i j b (M*N) := by
  have eq := Roster.Data.labelled (sound D w c g) (a.b.c i*M*N)
    (fun u y => (test a i j b (y.2.2.2,D.fill q d u y) (M*N):ℂ))
    (scaled D w c g (sound D w c g) fixed)
  refine eq.trans ?_
  unfold sumAt
  refine sum_congr rfl fun u _ => sum_congr rfl fun y _ => ?_
  have e : (Z).eligible u y ↔ Squarefree (whole (D.fill q d u y)) :=
    D.eligible A q d w c _ _ _ u y
  have k : (Z).s.wt u * (Z).innerWeight y = (∏ i, w i (D.fill q d u y i)) * c y.2.2.2 :=
    D.price_eq A q d w c _ _ _ u y
  exact if_congr e (by rw [k]) rfl

variable {κ : Type} {K : Finset κ} {z : κ → ℂ} {f : κ → Pos m l → ℕ → ℂ}

include g h in
theorem separation (eq : ∀ p : Coord m l, (∀ i, 1 ≤ p i) → (∀ i, (p i:ℝ) ≤ N₀) →
    (if Holds tests p then (1:ℂ) else 0) = ∑ k ∈ K, z k * ∏ i, f k i (p i)) (n : ℕ) :
    (∑ t ∈ A, c t.1 * (test a i j b t n:ℂ)) =
      ∑ k ∈ K, z k * D.sumAt A q d (f k) c a i j b n := by
  rw [reindex D g.aligned]
  simp only [sumAt,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨lo,hi⟩ := valid_coords g.aligned hu hy h.coords
  have e := eq _ lo hi
  simp only [recover_membership g h hu hy]
  by_cases sf : Squarefree (whole (D.fill q d u y))
  · simp only [sf,ite_true,and_true]
    rw [show (∑ k ∈ K, z k * ((∏ i, f k i (D.fill q d u y i)) * c y.2.2.2 *
          (test a i j b (y.2.2.2,D.fill q d u y) n:ℂ))) =
        (∑ k ∈ K, z k * ∏ i, f k i (D.fill q d u y i)) *
          (c y.2.2.2 * (test a i j b (y.2.2.2,D.fill q d u y) n:ℂ)) by
          rw [sum_mul]
          exact sum_congr rfl fun _ _ => by ring,← e]
    split <;> simp
  simp [sf]

end Gap287.G41.Slot.Deal
end G41DetectSeparation
