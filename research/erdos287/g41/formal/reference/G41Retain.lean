import G41RefCollapse

/-! Each retained tuple gives two actual rows with a nonzero reference
contribution. A different list of marks is allowed for each estimate. -/
noncomputable section
namespace Gap287.G41.Retain
open Real Finset Slots Univariate Pairing Collapse
open scoped Classical
set_option maxHeartbeats 2900000

variable {k : ℕ} {a : Main.Data} {E : Finset ℕ} {l r : Option ℕ} {x : Tuple a.b.k}

def both (E : Finset ℕ) (x : Tuple k) : Row k × Row k := (left x,right E x)

theorem inverse (h : x ∈ box a false E l r) : pack E (left x) (right E x) = x := by
  funext ⟨i,t⟩
  have m := Fintype.mem_piFinset.mp h (i,true)
  cases t
  · rfl
  · by_cases e : i.val ∈ E
    · simp [pack,right,e]
    · have u : x (i,true) = 1 := by simpa [S,small,label,e,exactSet] using m
      simp [pack,e,u]

theorem projection (h : x ∈ box a false E l r) (i : Fin a.b.k) :
    left x i ∈ side a false l i ∧ right E x i ∈ side a false r i := by
  have y := Fintype.mem_piFinset.mp h (i,false)
  have z := Fintype.mem_piFinset.mp h (i,true)
  by_cases e : i.val ∈ E <;> by_cases f : l = some i.val <;> by_cases g : r = some i.val <;>
    simp [S,small,label,exactSet,side,left,right,e,f,g] at y z ⊢ <;> first | exact ⟨y,z⟩ | exact y

theorem vertex (d : Fin a.b.k → Bool)
    (sq : Squarefree (∏ i, x i)) (B : Finset (Idx a.b.k))
    (b : ∀ t, t ∈ B ↔ t.2 = d t.1 ∧ l ≠ some t.1.val)
    (h : ∀ i, x (i,d i) ∈ side a false l i)
    (cut : Truncation.fits a.v B x) : (fun i => x (i,d i)) ∈ rows a l := by
  let g (i : Fin a.b.k) := (i,d i)
  have inj : Function.Injective g := fun _ _ he => congrArg Prod.fst he
  have dvd : (∏ i, x (g i)) ∣ ∏ t, x t := by
    have q := prod_dvd_prod_of_subset (univ.image g) univ x (subset_univ _)
    rw [prod_image inj.injOn] at q
    exact q
  have e : B = (univ.filter (fun i : Fin a.b.k => l ≠ some i.val)).image g := by
    ext t
    rw [b,mem_image]
    obtain ⟨i,y⟩ := t
    simp [g,eq_comm,and_comm]
  have ok (i : Fin a.b.k) :
      x (i,d i) ∈ (if l = some i.val then Polynomial.extended a.v else Polynomial.ordinary a.v) ∧
      Nat.Coprime (x (i,d i)) a.R := by
    have m := h i
    by_cases p : l = some i.val <;>
      simpa [p,side,Univariate.long,Polynomial.allowed] using m
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => (ok i).1,
    fun n dn => sq n (dn.trans dvd),Nat.coprime_prod_left_iff.mpr (fun i _ => (ok i).2),?_⟩
  rw [Truncation.fits,e,prod_image inj.injOn,prod_filter] at cut
  simpa only [ite_not,g] using cut

theorem bothIn (h : x ∈ kept a E l r) : both E x ∈ area a l r := by
  obtain ⟨u,v,w,t⟩ := Truncation.member.mp h
  have p : x ∈ box a false E l r := Fintype.mem_piFinset.mpr u
  refine mem_product.mpr ⟨vertex (fun _ => false) v (L a.b.k l) ?_
    (fun i => (projection p i).1) w,vertex (fun i => decide (i.val ∈ E)) v (A a.b.k E r)
      ?_ (fun i => (projection p i).2) t⟩
  · intro y;simp [L]
  · rintro ⟨i,o⟩
    cases o <;> simp [A]

theorem recoverBoth (h : x ∈ kept a E l r) : pack E (both E x).1 (both E x).2 = x :=
  inverse (a := a) (l := l) (r := r) (Fintype.mem_piFinset.mpr (Truncation.member.mp h).1)

theorem included (h : x ∈ kept a E l r) :
    term a E (pool a l r) l r (both E x) = Truncation.weight (w a E l r) x := by
  have b := bothIn h
  have s := mem_product.mp b
  have g : aligned E (pool a l r) (both E x).1 (both E x).2 := by
    apply fullAligned (Rounding.rowSquarefree s.1) (Rounding.rowSquarefree s.2) primes
    intro i hi
    simp [both,left,right,hi]
  exact (termFull b g).trans (congrArg _ (recoverBoth h))

theorem lower (u : Estimates a) (E : Finset ℕ) (l r : Option ℕ) :
    Slots.mass a E l r ≤ ∑ z ∈ area a l r, term a E (pool a l r) l r z := by
  have inj : Set.InjOn (both E) (↑(kept a E l r) : Set (Tuple a.b.k)) := by
    intro x hx y hy e
    have t := congrArg (fun v => pack E v.1 v.2) e
    exact (recoverBoth hx).symm.trans (t.trans (recoverBoth hy))
  have sub : (kept a E l r).image (both E) ⊆ area a l r := by
    intro z hz
    obtain ⟨x,h,rfl⟩ := mem_image.mp hz
    exact bothIn h
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun i h _ => nn u h Subset.rfl E))
  rw [sum_image inj]
  exact le_of_eq (sum_congr rfl (fun _ h => (included h).symm))

#print axioms inverse
#print axioms projection
#print axioms vertex
#print axioms bothIn
#print axioms recoverBoth
#print axioms included
#print axioms lower
end Gap287.G41.Retain
