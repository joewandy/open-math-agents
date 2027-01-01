import G41HBBlendCodes

/-! Ordered raw terms for a single signed request. The order of the
coordinates is auxiliary assignment, short word, marks, late word.
Distinct terms retain their coefficients even at equal moduli. -/
noncomputable section
namespace Gap287.G41.HB.Blend
open Finset Rosser
open scoped Classical
set_option maxHeartbeats 2800000

abbrev Raw := Roots.Assignment × List ℕ × List ℕ × List ℕ

def branchRequest (a : Main.Data) (b z : ℝ) (early u adapt : Bool) (t : List ℕ) : Term.Request :=
  let d := b-(Draws.logs a.v t).sum
  ⟨Slot.top z d adapt,d,early,u⟩

private abbrev Index := Σ _ : List ℕ, Σ _ : Roots.Assignment, Term.Pair

private def unpack (p : Index) : Raw := (p.2.1,p.2.2.1,p.1,p.2.2.2)
private def pack (r : Raw) : Index := ⟨r.2.2.1,r.1,r.2.1,r.2.2.2⟩

private theorem inj : Function.Injective unpack := by
  have inv : Function.LeftInverse pack unpack := by rintro ⟨t,A,s,r⟩; rfl
  exact inv.injective

private def indices (a : Main.Data) (v i : ℕ) (F : Finset Roots.Assignment)
    (J : Finset (List ℕ)) (x b z : ℝ) (early u adapt neg : Bool) : Finset Index :=
  (J.filter List.Nodup).sigma fun t => F.sigma fun A =>
    (Term.words a v (branchRequest a b z early u adapt t) A).filter fun w =>
      (neg = true → 2*directEnd ≤ b-(Draws.logs a.v t).sum) ∧
        CRT.modulus a.b i A (Term.primes w t.toFinset) ∈ Large.mainRange x

def pool (a : Main.Data) (v i : ℕ) (F : Finset Roots.Assignment)
    (J : Finset (List ℕ)) (x b z : ℝ) (early u adapt neg : Bool) : Finset Raw :=
  (indices a v i F J x b z early u adapt neg).image unpack

variable {a : Main.Data} {v i j n : ℕ} {F : Finset Roots.Assignment}
    {J : Finset (List ℕ)} {x b z : ℝ} {early u adapt neg : Bool}
    {c : Roots.Assignment → ℝ} {E : Roots.Assignment} {s t r : List ℕ}

private theorem unpack_mem {T : Finset Index} {p : Index} :
    unpack p ∈ T.image unpack ↔ p ∈ T := by
  constructor
  · intro h
    obtain ⟨q,hq,eq⟩ := mem_image.mp h
    exact inj eq ▸ hq
  exact mem_image_of_mem _

theorem mem_pool :
    (E,s,t,r) ∈ pool a v i F J x b z early u adapt neg ↔
      E ∈ F ∧ t ∈ J ∧ t.Nodup ∧
      (neg = true → 2*directEnd ≤ b-(Draws.logs a.v t).sum) ∧
      (s,r) ∈ Term.words a v ⟨Slot.top z (b-(Draws.logs a.v t).sum) adapt,
        b-(Draws.logs a.v t).sum,early,u⟩ E ∧
      CRT.modulus a.b i E (Term.primes (s,r) t.toFinset) ∈ Large.mainRange x := by
  rw [pool,← show unpack ⟨t,E,s,r⟩ = (E,s,t,r) from rfl,unpack_mem]
  simp only [indices,mem_sigma,mem_filter,branchRequest]
  tauto

def value (a : Main.Data) (i j : ℕ) (c : Roots.Assignment → ℝ) (w : Raw) (n : ℕ) : ℂ :=
  (c w.1:ℂ) * (Word.sign w.2.1 w.2.2.2:ℂ) *
    (Center.test a i j w.1 (Term.primes (w.2.1,w.2.2.2) w.2.2.1.toFinset) n:ℂ)

def branch (a : Main.Data) (v i j : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (J : Finset (List ℕ)) (x b z : ℝ)
    (early u adapt neg : Bool) (n : ℕ) : ℂ :=
  ∑ w ∈ pool a v i F J x b z early u adapt neg, value a i j c w n

theorem pool_sum (G : Raw → ℂ) :
    (∑ w ∈ pool a v i F J x b z early u adapt neg, G w) =
      ∑ t ∈ J.filter List.Nodup, ∑ A ∈ F, ∑ w ∈
        (Term.words a v (branchRequest a b z early u adapt t) A).filter
          (fun w => (neg = true → 2*directEnd ≤ b-(Draws.logs a.v t).sum) ∧
            CRT.modulus a.b i A (Term.primes w t.toFinset) ∈ Large.mainRange x),
        G (A,w.1,t,w.2) := by
  rw [pool,sum_image inj.injOn,indices,sum_sigma]
  exact sum_congr rfl fun _ _ => by rw [sum_sigma]; rfl

theorem branch_sum :
    branch a v i j F c J x b z early u adapt neg n =
    ∑ t ∈ J.filter List.Nodup,
      if neg = true → 2*directEnd ≤ b-(Draws.logs a.v t).sum then
        (Center.kernel a v i j F c t.toFinset x (branchRequest a b z early u adapt t) n:ℂ)
      else 0 := by
  rw [branch,pool_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases g : neg = true → 2*directEnd ≤ b-(Draws.logs a.v t).sum
  · rw [ite_eq_left g,Center.kernel,Complex.ofReal_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [sum_filter,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun w _ => ?_
    by_cases y : CRT.modulus a.b i A (Term.primes w t.toFinset) ∈ Large.mainRange x
    · rw [ite_eq_left (And.intro g y),ite_eq_left y,Complex.ofReal_mul]
      simp only [value,mul_assoc,Prod.mk.eta]
    simp only [y,and_false,ite_false,Complex.ofReal_zero,mul_zero]
  rw [ite_eq_right g]
  exact sum_eq_zero fun _ _ => by simp only [sum_filter,g,false_and,ite_false,sum_const_zero]

#print axioms mem_pool
#print axioms pool_sum
#print axioms branch_sum
end Gap287.G41.HB.Blend
end
