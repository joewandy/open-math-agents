import G41ClassicalEncode

/-! The original retained range implies positivity and all coordinate
bounds on the actual tuple. -/
noncomputable section
namespace Gap287.G41.Slot
open Finset Real Rosser Large Setup
open scoped Classical
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

variable {m l i j v : ℕ} {a : Main.Data} {x b z : ℝ} {early u adapt neg : Bool}
  {s : List ℕ} {p : Pos m l → ℕ} {A : Roots.Assignment}

theorem retained (g : Genuine a.b v) (hi : i ∈ a.test.labels)
    (ok : Roots.Valid a v i j A) (vp : 0 < a.v) (xo : 1 ≤ x)
    (allow : Term.Allowed a v (request a.v b z early u adapt p) (primes p).toFinset)
    (aux : auxiliary p = Smooth.auxMod A) (sh : p .short = s.prod)
    (h : accepted a v i A s x b z early u adapt neg p) :
    (∀ k, 1 ≤ p k ∧ (p k:ℝ) ≤ x) ∧
      Holds (gate m l (F a.b i) x a.v b u neg) p ∧
      cheap x (F a.b i) A.card s.length m l := by
  obtain ⟨nd,gu,hw,range⟩ := h
  have fp : 0 < F a.b i :=
    Nat.mul_pos (slopeRange a.b hi).1 ((Nat.zero_le _).trans_lt g.interval.2)
  have qp : 0 < CRT.modulus a.b i A (Term.primes (s,late p) (primes p).toFinset) :=
    Nat.mul_pos fp (prod_pos fun q hq => (Term.supported allow ok hw q hq).1.pos)
  have eq : CRT.modulus a.b i A (Term.primes (s,late p) (primes p).toFinset) =
      F a.b i * whole p := by
    rw [(measure g hi ok nd allow hw).1,whole_eq,← auxiliary,aux,sh]
  rw [eq] at qp
  obtain ⟨lo,up,good⟩ := (actual_range g hi ok p x nd allow hw aux sh rfl).mp range
  have bound (k) : 1 ≤ p k ∧ (p k:ℝ) ≤ x := by
    have div : p k ∣ F a.b i * whole p :=
      dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map_of_mem (all_mem k))) _
    exact ⟨Nat.pos_of_dvd_of_pos div qp,
      (Nat.cast_le.mpr ((Nat.le_of_dvd qp div).trans up)).trans (edge_ceiling xo).2⟩
  have w := (ruleSpec.mp (mem_product.mp hw).2).2
  exact ⟨bound,(gate_spec p (fun k => (bound k).1) fp vp).mpr
    ⟨nd,w.1,w.2,gu,lo,up⟩,good⟩

#print axioms retained
end Gap287.G41.Slot
end
