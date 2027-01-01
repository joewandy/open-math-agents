import G41ClassicalRectangle

/-! Exact compression of the rectangular sum by its three integer
products. The auxiliary label and hence its residue remain intact. -/
noncomputable section
namespace Gap287.G41.Smooth
open Real Finset
open scoped Classical
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false

namespace Rectangle
variable {H R T : Type}

theorem group (V : Finset R) (i : R → ℕ) (a : R → ℂ) (k : ℕ → ℂ) :
    (∑ j ∈ V.image i, (∑ v ∈ V with i v = j, a v) * k j) = ∑ v ∈ V, a v * k (i v) := by
  rw [← sum_fiberwise_of_maps_to (fun _ hv => mem_image_of_mem i hv) (fun v => a v * k (i v))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]

theorem group₂ (V : Finset R) (W : Finset T) (i : R → ℕ) (c : T → ℕ)
    (a : R → ℂ) (b : T → ℂ) (g : ℂ) (k : ℕ → ℕ → ℂ) :
    (∑ j ∈ V.image i, ∑ r ∈ W.image c,
      (∑ v ∈ V with i v = j, a v) * (∑ t ∈ W with c t = r, b t) * g * k j r) =
      ∑ v ∈ V, ∑ t ∈ W, a v * b t * g * k (i v) (c t) := by
  calc
    _ = ∑ j ∈ V.image i, (∑ v ∈ V with i v = j, a v) *
          (∑ r ∈ W.image c, (∑ t ∈ W with c t = r, b t) * (g * k j r)) := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun r _ => by simp only [mul_assoc]
    _ = _ := by
      rw [group V i a]
      refine sum_congr rfl fun v _ => ?_
      rw [group W c b (fun r => g * k (i v) r),mul_sum]
      exact sum_congr rfl fun t _ => by simp only [mul_assoc]

theorem block_kernel (P : Rectangle H R T) (n : ℕ) :
    P.block.kernel n = P.kernel n := by
  let test (q : ℕ) (h : H) (i c : ℕ) :=
    (entry P.f P.B P.A P.a₀ q (i*c) (P.b h) n : ℂ)
  have hq : ∀ h ∈ P.U, P.q h ∈ P.U.image P.q := fun _ h => mem_image_of_mem P.q h
  rw [kernel,← sum_fiberwise_of_maps_to hq (fun h => ∑ v ∈ P.V, ∑ t ∈ P.W,
    P.α (P.q h) v * P.β (P.q h) t * P.γ h * test (P.q h) h (P.i v) (P.c t))]
  rw [Block.kernel]
  refine sum_congr rfl fun q _ => ?_
  calc
    _ = ∑ h ∈ P.block.L q, ∑ i ∈ P.block.I, ∑ c ∈ P.block.S,
          P.block.α q i * P.block.β q c * P.block.γ q h * test q h i c := by
      rw [sum_comm (s:=P.block.L q) (t:=P.block.I)]
      exact sum_congr rfl fun i _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun h hh => ?_
      have eq : P.q h = q := (mem_filter.mp hh).2
      rw [eq]
      exact group₂ P.V P.W P.i P.c (P.α q) (P.β q) (P.γ h) (test q h)

#print axioms group₂
#print axioms block_kernel
end Rectangle

theorem Packed.of_rectangles {H R T κ : Type} {x y : ℝ} {K : ℕ → ℝ}
    (U : Finset κ) (z : κ → ℂ) (P : κ → Rectangle H R T)
    (ok : ∀ k ∈ U, (P k).Valid (log x))
    (bound : (∑ k ∈ U, ‖z k‖) ≤ loss (log x))
    (eq : ∀ n : ℕ, y < n → (n:ℝ) < x → (K n:ℂ) = ∑ k ∈ U, z k * (P k).kernel n) :
    Packed x y K := by
  refine ⟨H,κ,U,z,fun k => (P k).block,fun k hk => (ok k hk).block,bound,?_⟩
  exact fun n lo hi => by simpa only [Rectangle.block_kernel] using eq n lo hi

theorem Packed.of_dependent {H κ : Type} {R T : κ → Type} {x y : ℝ} {K : ℕ → ℝ}
    (U : Finset κ) (z : κ → ℂ) (P : ∀ k, Rectangle H (R k) (T k))
    (ok : ∀ k ∈ U, (P k).Valid (log x))
    (bound : (∑ k ∈ U, ‖z k‖) ≤ loss (log x))
    (eq : ∀ n : ℕ, y < n → (n:ℝ) < x → (K n:ℂ) = ∑ k ∈ U, z k * (P k).kernel n) :
    Packed x y K := by
  refine ⟨H,κ,U,z,fun k => (P k).block,fun k hk => (ok k hk).block,bound,?_⟩
  exact fun n lo hi => by simpa only [Rectangle.block_kernel] using eq n lo hi

#print axioms Packed.of_rectangles
#print axioms Packed.of_dependent
end Gap287.G41.Smooth
end
