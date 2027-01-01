import G41ClassicalSourceBox
import G41CodeSeparation

/-! At every reconstructed triple, expand the fixed tests and split
the product of coordinate fees. The coprimality check is retained
on the two projected products even when the other tests fail. -/
noncomputable section
namespace Gap287.G41.Slot.Cut
open Finset Real Setup
open scoped Classical
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false

variable {m l : ℕ} {A : Box m l} {C : Cut m l} {a : Main.Data} {i j : ℕ}
  {q : Pos m l → ℕ} {b : Roots.Assignment → ℕ}
  {Y : Roots.Assignment × (Pos m l → ℕ) → Finset ℕ}
  {coeff : Roots.Assignment → ℂ} {w N : ℝ} {tests : List (Test (Pos m l))}

theorem collect {J H R T : Type} (S : Finset J) (U : Finset H) (V : Finset R)
    (W : Finset T) (z : J → ℂ) (f : J → H → R → T → ℂ) :
    (∑ k ∈ S, z k * ∑ h ∈ U, ∑ v ∈ V, ∑ t ∈ W, f k h v t) =
      ∑ h ∈ U, ∑ v ∈ V, ∑ t ∈ W, ∑ k ∈ S, z k * f k h v t := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_comm

theorem separate {J : Type} (S : Finset J) (z : J → ℂ)
    (g : J → Pos m l → ℕ → ℂ) (E : Roots.Assignment) (v u : Pos m l → ℕ)
    (coef t : ℂ)
    (h : (if Holds tests (C.merge E v u) then (1:ℂ) else 0) =
      ∑ k ∈ S, z k * ∏ x, g k x (C.merge E v u x)) :
    (if Holds tests (C.merge E v u) ∧ (Smooth.auxMod E).Coprime (C.i v * C.c u)
      then coef * t else 0) =
    ∑ k ∈ S, z k * if (Smooth.auxMod E).Coprime (C.i v * C.c u) then
      fee (g k) C.rows v * fee (g k) C.cols u *
        (coef * (g k .shared (Smooth.auxMod E) * g k .extra 1)) * t else 0 := by
  by_cases cp : (Smooth.auxMod E).Coprime (C.i v * C.c u)
  · calc
      _ = (if Holds tests (C.merge E v u) then (1:ℂ) else 0) * coef * t := by
        by_cases yes : Holds tests (C.merge E v u)
        · rw [ite_eq_left (And.intro yes cp),ite_eq_left yes,one_mul]
        rw [ite_eq_right (not_and_of_not_left _ yes),ite_eq_right yes,zero_mul,zero_mul]
      _ = _ := by
        rw [h,sum_mul,sum_mul]
        refine sum_congr rfl fun k _ => ?_
        rw [merge_fee,ite_eq_left cp]
        ring
  rw [ite_eq_right (not_and_of_not_right _ cp),eq_comm]
  exact sum_eq_zero fun _ _ => by rw [ite_eq_right cp,mul_zero]

theorem Source.table (s : C.Source A a i j q b Y w) (r : C.Replete A tests N)
    (coeff : Roots.Assignment → ℂ) (n : ℕ) :
    (∑ t ∈ A, coeff t.1 * (Center.test a i j t.1 (Y t) n : ℂ)) =
    ∑ E ∈ A.image Prod.fst, ∑ v ∈ project A C.rows, ∑ u ∈ project A C.cols,
      if Holds tests (C.merge E v u) ∧ (Smooth.auxMod E).Coprime (C.i v*C.c u) then
        coeff E * (Smooth.entry (F a.b i) (a.b.c i) (Smooth.signedRoot a.b i j)
          (a.b.T i a.b.r) (Smooth.auxMod E) (C.i v*C.c u) (b E) n : ℂ) else 0 := by
  let G := fun t : Roots.Assignment × (Pos m l → ℕ) =>
    coeff t.1 * (Smooth.entry (F a.b i) (a.b.c i) (Smooth.signedRoot a.b i j)
      (a.b.T i a.b.r) (Smooth.auxMod t.1) (C.i t.2 * C.c t.2) (b t.1) n : ℂ)
  calc
    _ = ∑ t ∈ A, G t := sum_congr rfl fun t ht => by rw [s.test t ht]
    _ = _ := by
      rw [r.grid_sum]
      refine sum_congr ?_ fun E _ => sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
      · ext E
        simp only [mem_image]
      exact if_congr Iff.rfl (by simp only [G,merge_i,merge_c]) rfl

theorem Replete.combination (r : C.Replete A tests N) (s : C.Source A a i j q b Y w)
    (rk : C.Ranks A w) (hc : ∀ E ∈ A.image Prod.fst, ‖coeff E‖ ≤ 1) :
    ∃ (J : Type) (T : Finset J) (z : J → ℂ)
      (P : J → Smooth.Rectangle Roots.Assignment (Pos m l → ℕ) (Pos m l → ℕ)),
      (∑ k ∈ T, ‖z k‖) ≤ (50*log N)^tests.length ∧
      (∀ k ∈ T, (P k).Valid w) ∧
      ∀ n, (∑ t ∈ A, coeff t.1 * (Center.test a i j t.1 (Y t) n : ℂ)) =
        ∑ k ∈ T, z k * (P k).kernel n := by
  obtain ⟨J,T,z,g,size,op,eq⟩ := span_tests r.large tests r.bounded
  refine ⟨J,T,z,fun k => (C.rect A a i j q b coeff (g k)).gated,size,
    fun k _ => s.valid r rk hc (op k),?_⟩
  intro n
  rw [s.table r]
  simp only [Smooth.Rectangle.gated_kernel,rect]
  rw [collect]
  refine sum_congr rfl fun E he => sum_congr rfl fun v hv => sum_congr rfl fun u hu => ?_
  have bound := r.interior (E:=E) (by simpa only [mem_image] using he) hv hu
  exact separate T z g E v u (coeff E) _ (eq _ (fun k => (bound k).1) (fun k => (bound k).2))

#print axioms collect
#print axioms separate
#print axioms Source.table
#print axioms Replete.combination
end Gap287.G41.Slot.Cut
end
