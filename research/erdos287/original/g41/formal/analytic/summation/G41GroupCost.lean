import G41GroupInsert

noncomputable section G41DetectAmount

/-! Recover the exact signed kernel. We normalize only the auxiliary
coefficient and sign. The common scale is charged once per group. -/
namespace Gap287.G41.Slot.Grouping
open Finset Real Rosser HB Deal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {m l n h : ℕ} {f : Input m} {w : Raw} {T : Finset Raw}
    {q d : PartSize} {p : Coord m l} {E : Roots.Assignment} {s : List ℕ}
    {c : Roots.Assignment → ℝ}
    (a : Legal f) (r : Group f n h l T) (s₀ : Split f q d)
local notation "A" => labels m l T q d

def norm (f : Input m) := exp ((log f.x)^(0.034:ℝ))
def rate (f : Input m) (c : Roots.Assignment → ℝ) (h l : ℕ) (E : Roots.Assignment) : ℂ :=
  (c E:ℂ) * (((-1:ℝ)^(h+l)):ℂ) / (norm f:ℂ)
def entry (f : Input m) (t : Record m l) (z : ℕ) :=
  Center.test f.a f.i f.j t.1 (Term.primes (word f t,late t.2) (primes t.2).toFinset) z
def feeTotal (f : Input m) (c : Roots.Assignment → ℝ) (h l : ℕ) (T : Finset Raw)
    (q d : PartSize) (z : ℕ) :=
  ∑ t ∈ labels m l T q d, rate f c h l t.1 * (entry f t z:ℂ)
def sum (f : Input m) (c : Roots.Assignment → ℝ) (T : Finset Raw) (z : ℕ) :=
  ∑ w ∈ T, Blend.value f.a f.i f.j c w z

theorem norm_eq (f : Input m) : ‖(norm f:ℂ)‖ = exp ((log f.x)^(0.034:ℝ)) := by
  rw [Complex.norm_real,Real.norm_eq_abs,norm,abs_of_pos (exp_pos _)]

include a r in
theorem price (e : Roots.Expansion f.a f.v f.i f.j f.F c)
    (hn : n < Blend.lengths (log f.x)) : ∀ E ∈ (A).image Prod.fst, ‖rate f c h l E‖ ≤ 1 := by
  intro E he
  obtain ⟨t,ht,rfl⟩ := mem_image.mp he
  obtain ⟨ok,_,_,_,size,_⟩ := facts a r ht
  have b := Blend.coefficient_at a.scale e ok (by rw [size];exact Nat.le_of_lt_succ hn)
  have one : ‖(((-1:ℝ)^(h+l)):ℂ)‖ = 1 := by simp
  rw [rate,norm_div,norm_mul,norm_eq,one,mul_one]
  exact div_le_one_of_le₀ b (exp_pos _).le

include a r in
theorem amount (q d : PartSize) (c : Roots.Assignment → ℝ) (z : ℕ) :
    sum f c T z = (norm f:ℂ) * feeTotal f c h l T q d z := by
  rw [sum,feeTotal,mul_sum]
  refine sum_bij (fun w _ => encodeAt m l q d w)
    (fun w hw => member m l q d hw) ?_ ?_ ?_
  · intro w hw y hy e
    exact (recover a q d (r.sub hw)).symm.trans
      ((congrArg (back f) e).trans (recover a q d (r.sub hy)))
  · intro t ht
    obtain ⟨w,hw,e⟩ := mem_labels.mp ht
    exact ⟨w,hw,e⟩
  intro w hw
  have u := r.sub hw
  have b : (norm f:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  have t : entry f (encodeAt m l q d w) z =
      Center.test f.a f.i f.j w.1 (Term.primes (w.2.1,w.2.2.2) w.2.2.1.toFinset) z := by
    change Center.test f.a f.i f.j w.1
      (Term.primes (decode f w.2.1.prod,late (coord m l q d w))
        (primes (coord m l q d w)).toFinset) z = _
    rw [decoded _ (prior (data u).1).2.2,coord_late _ _ _ _ (lengths a u).2,
      coord_marks _ _ _ _ (lengths a u).1]
  rw [t,Blend.value,Word.sign,(data u).2.2.1,(data u).2.2.2,rate]
  simp only [encodeAt]
  field_simp
  rw [Complex.ofReal_pow]
  ring

include a in
theorem bounds (hl : l ≤ 10^12) :
    Bounded (f.tests l) (Blend.bound (log f.x)) :=
  Blend.bounded a.scale.last a.marked hl a.scale.fp a.scale.fixedEdge a.vp
    a.scale.lo a.scale.pos a.size _ _

include a r s₀ in
theorem coords : ∀ t ∈ A, ∀ i, 1 ≤ t.2 i ∧ (t.2 i:ℝ) ≤ Blend.bound (log f.x) := by
  intro t ht i
  obtain ⟨d,e⟩ := (details a r s₀ ht).1 i
  exact ⟨d,e.trans ((le_add_of_nonneg_right zero_le_one).trans
    (Blend.bound_endpoint a.scale.last a.scale.pos))⟩

include a r s₀ in
theorem stage (e : T.Nonempty) (hl : l ≤ 10^12) :
    ∃ b, Stage f.a f.v f.i f.j f.x A q d b ∧
      Closed A q d (f.tests l) (Blend.bound (log f.x)) ∧
      ∀ t ∈ A, ∀ z, entry f t z = Deal.test f.a f.i f.j b t z := by
  obtain ⟨b,g,sf,eq⟩ := stage_of_kept (n:=n) (h:=h)
    a.genuine a.hi a.hj a.ne (raw_full m l q d e) (word f)
    (fun _ h => usable a r s₀ h) (fun _ h => (facts a r h).2.2.2.2)
    (alignment m l T q d) (fun _ h => auxiliary_eq a r s₀ h)
  exact ⟨b,g,⟨Blend.bound_large a.scale.last,bounds a hl,coords a r s₀,sf,
    fun _ he _ hq hd hx => closed a r s₀ sf he hq hd hx⟩,eq⟩

end Gap287.G41.Slot.Grouping
end G41DetectAmount
