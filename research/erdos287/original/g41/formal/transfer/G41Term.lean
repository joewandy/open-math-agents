import G41PairReturn
import G41WordModel
import G41Error

/-! One pair of sieve words on a fixed set of marks. The definition of
the auxiliary sum retains every assignment, even at the same modulus. -/
noncomputable section
namespace Gap287.G41.Term
open Finset Rosser Partner
open scoped Classical
set_option maxHeartbeats 2800000

structure Request where
  z : ℝ
  d : ℝ
  early : Bool
  late : Bool

def up (z d : ℝ) : Request := ⟨z,d,true,true⟩
def switched := up reverseEnd reverseLevel

variable {a : Main.Data} {v i j : ℕ} {F : Finset Roots.Assignment}
variable {c : Roots.Assignment → ℝ} {J : Finset ℕ} {q : Request}

def fold (a : Main.Data) (v : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (q : Request)
    (f : Roots.Assignment → List ℕ → List ℕ → ℝ) :=
  ∑ A ∈ F, c A * ∑ s ∈ rules (S a v) q.early (shortLevel a.v),
    ∑ l ∈ rules (L a v q.z) q.late (q.d*a.v), f A s l

def coefficient (a : Main.Data) (v : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (J : Finset ℕ) (q : Request) :=
  fold a v F c q (fun A s l => Word.entry (A.image Prod.fst) s l J)

def scale (a : Main.Data) := 1/(a.w*a.v*a.I^a.b.k)

def sumModel (a : Main.Data) (v i j : ℕ) (u : Bool) :=
  ∑ H ∈ (S a v).powerset, Odds.prob (S a v) Odds.prior H *
    Tilt.hitModel a.b.k a.v a.R {i,j} H *
    weight (S a v) u (shortLevel a.v) (Odds.flag H)

theorem split (e : Roots.Expansion a v i j F c) (b : Word.Blocks (S a v) (L a v q.z) J) :
    coefficient a v F c J q =
    sumModel a v i j q.early * weight (L a v q.z) q.late (q.d*a.v) Odds.prior *
      (∏ p ∈ J, Odds.prior p) :=
  (Word.actualJoint e b _ _ _ _).symm

theorem scaleCost (a : Main.Data) (v i j : ℕ) (u : Bool) :
    scale a * sumModel a v i j u =
      Partner.fixed a v * Odds.cost (S a v) (W a i j)
        (fun H => weight (S a v) u (shortLevel a.v) (Odds.flag H)) := by
  have pos (p) (h : p ∈ S a v) : Odds.prior p < 1 :=
    (Odds.compare (by decide : 2 ≤ 2) (Word.shortBig a v p h)).2.1
  rw [sumModel,Odds.cost,mul_sum,mul_sum]
  apply sum_congr rfl
  intro H h
  rw [← Odds.ratio (mem_powerset.mp h) pos,scale,W,Partner.fixed]
  generalize a.w * a.v = t
  by_cases tp : t = 0
  · simp [tp]
  field_simp

theorem dif (a : Main.Data) (v i j : ℕ) :
    scale a * (sumModel a v i j true - sumModel a v i j false) =
      Partner.fixed a v * difference a v i j := by
  rw [mul_sub,scaleCost,scaleCost,← mul_sub]
  unfold difference Odds.cost
  simp only [Odds.Δ,mul_sub,sum_sub_distrib]

def mix (pos : Bool) (d : ℝ) (f : Request → ℝ) :=
  if pos then f (up (min directEnd (d/2)) d)
  else if 2*directEnd ≤ d then
    -(f ⟨directEnd,d,true,false⟩ -
      (f (up directEnd d) - f ⟨directEnd,d,false,true⟩))
  else 0

def main (a : Main.Data) (v i j : ℕ) (q : Request) :=
  sumModel a v i j q.early * weight (L a v q.z) q.late (q.d*a.v) Odds.prior

theorem positive (a : Main.Data) (v i j : ℕ) (z d : ℝ) :
    scale a * main a v i j (up z d) = Partner.upper a v i j z d := by
  unfold main up
  dsimp only
  rw [← mul_assoc,scaleCost]
  rfl

theorem priced (a : Main.Data) (v i j : ℕ) (pos : Bool) (d : ℝ) :
    scale a * mix pos d (main a v i j) = Partner.direct a v i j pos d := by
  unfold mix Partner.direct
  split
  · exact positive ..
  split
  · unfold main up Partner.lower
    dsimp only
    rw [← sub_mul,← dif,show Partner.fixed a v * top a v i j = scale a * sumModel a v i j true
      from (scaleCost a v i j true).symm]
    ring
  exact mul_zero _

theorem plan {d : ℝ} (pos : Bool) (f g : Request → ℝ) (r t : ℝ)
    (e : ∀ q, q.z ≤ directEnd → f q = r * g q * t) :
    mix pos d f = r * mix pos d g * t := by
  have h : (up (min directEnd (d/2)) d).z ≤ directEnd := min_le_left _ _
  cases pos
  · simp only [mix,Bool.false_eq_true,if_false]
    split
    · rw [e _ le_rfl,e _ le_rfl,e _ le_rfl]
      ring
    simp
  simp only [mix,if_true,e _ h]

def onInput (Z v : ℕ) (V : ℝ) (h : ℕ → ℝ) (q : Request) :=
  weight (short Z v V) q.early (shortLevel V) h *
    weight (long Z v V q.z) q.late (q.d*V) h

theorem directWeight (Z v : ℕ) (V : ℝ) (r : Cells.Row) (d : ℝ) (h : ℕ → ℝ) :
    Rosser.directWeight Z v V d (Draws.sign r) true h =
    mix (Price.plus r) d (onInput Z v V h) := by
  unfold Rosser.directWeight Draws.sign
  cases Price.plus r
  · simp only [mix,Bool.false_eq_true,if_false,show ¬(0:ℝ) ≤ -1 by norm_num,
      true_and,neg_one_mul]
    split
    · simp only [lowerPair,combine,onInput,up]
      ring
    rfl
  simp [mix,upperPair,onInput,up]

theorem requestDiff {d : ℝ} (pos : Bool) (f g : Request → ℝ) (r t : ℝ)
    (e : ∀ q, q.z ≤ directEnd → f q - g q = r * main a v i j q * t) :
    mix pos d f - mix pos d g = r * mix pos d (main a v i j) * t := by
  rw [← plan pos (fun q => f q-g q) (main a v i j) _ _ e]
  cases pos <;> simp only [mix,Bool.false_eq_true,if_false,if_true]
  split <;> ring

#print axioms split
#print axioms scaleCost
#print axioms dif
#print axioms positive
#print axioms priced
#print axioms plan
#print axioms directWeight
#print axioms requestDiff
end Gap287.G41.Term
