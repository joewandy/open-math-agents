import G41HBTrim
import G41DoubleApplied
import G41DoubleReal

/-! Actual short weights in the first square and the matching long window. -/
noncomputable section
namespace Gap287.G41.HB.Windows
open Finset Real Separate Gap287.G41.Double
open scoped Classical
set_option maxHeartbeats 2400000

variable {x S : ℝ} {k M U N F R : ℕ} {a : ZMod F} {α K : ℕ → ℝ} {β : ℕ → ℕ → ℂ}

theorem rates (h : Marked.Height k (log x)) : Rates.Height (log x) :=
  ⟨h.vp,by nlinarith only [h.kp,h.guard]⟩

theorem Size.min (s : Size x M U N) : 1 ≤ (M:ℝ) := Nat.one_le_cast.mpr s.mp

theorem Size.max (s : Size x M U N) (h : Marked.Height k (log x)) (xp : 0 < x) :
    (M:ℝ) ≤ exp (3*log x) := by
  apply s.upper.trans
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by norm_num) xp.ne',log_exp]
  linarith only [OrderBox.large h,log_le_self (by norm_num : (0:ℝ) ≤ 256)]

theorem Size.short (s : Size x M U N) (h : Marked.Height k (log x)) : log N ≤ 2*log x := by
  linarith only [s.hi,h.vp]

theorem Input.prepare (e : Input x a N β) (h : Marked.Height k (log x)) (xp : 0 < x)
    (s : Size x M U N) (sp : 1 ≤ S) (sn : S * Rates.tolerance (log x) ≤ N) :
    Rates.prepared (log x) S F R N (β 1) :=
  Rates.ofPrefix xp rfl (rates h) sp sn s.np (s.short h) (Nat.cast_nonneg N) le_rfl
    β e.mask e.moments e.signed

theorem Size.support (s : Size x M U N) (u : ℕ) (hu : u ∈ Icc M U) :
    (M:ℝ) ≤ u ∧ (u:ℝ) ≤ 4*M := by
  obtain ⟨l,r⟩ := mem_Icc.mp hu
  exact ⟨Nat.cast_le.mpr l,by exact_mod_cast r.trans s.four⟩

theorem Size.sub (s : Size x M U N) :
    Icc M U ⊆ Icc 0 (Rates.window s.min).Y := by
  intro u hu
  have up := (s.support u hu).2
  apply mem_Icc.mpr
  refine ⟨Nat.zero_le _,(Nat.cast_le (α:=ℝ)).mp ?_⟩
  change (u:ℝ) ≤ ((⌈5*(M:ℝ)⌉₊:ℕ):ℝ)
  exact up.trans ((by linarith only [s.min] : 4*(M:ℝ) ≤ 5*M).trans (Nat.le_ceil _))

universe u v
variable {I : Type u} {J : Type v} {f : Double.Family I J} {fixedWeight : I → ℂ}

theorem Size.longSupport (s : Size x M U N) (α : ℕ → ℝ) (fixedWeight : I → ℂ)
    (i : I) (m : ℕ) (nz : Double.Family.long (Icc M U) fixedWeight α i m ≠ 0) :
    (M:ℝ) ≤ m ∧ (m:ℝ) ≤ 4*M :=
  Double.Family.longOn fixedWeight α s.support i m nz

theorem Square.longEnergy (r : Square x M U α) (s : Size x M U N)
    (h : Marked.Height k (log x)) (xp : 0 < x) (i : I) (l : ‖fixedWeight i‖ ≤ credit x) :
    (∑ m ∈ Icc 0 (Rates.window s.min).Y,
      ‖Double.Family.long (Icc M U) fixedWeight α i m‖ ^ 2) ≤ (M:ℝ) * Rates.weights (log x) := by
  rw [Double.Family.longEnergy fixedWeight α s.sub i]
  have p : 0 < credit x := exp_pos _
  calc
    _ ≤ (M:ℝ)*credit x * credit x^2 :=
      mul_le_mul (r.reserve s h xp) (pow_le_pow_left₀ (norm_nonneg _) l 2)
        (by positivity) (by positivity)
    _ = (M:ℝ)*credit x^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (credit_cube h) (Nat.cast_nonneg _)

theorem Input.form (e : Input x a N β) (s : Size x M U N)
    (expand : ∀ m ∈ Icc M U, α m ≠ 0 → ∀ n ∈ Icc 1 N, β 1 n ≠ 0 →
      (K (m*n):ℂ) = f.labelled fixedWeight (m*n)) :
    |rect (Icc M U) N α (fun n => (β 1 n).re) K| =
      ‖f.weighted (Rates.window s.min) N (β 1) (Double.Family.long (Icc M U) fixedWeight α)‖ :=
  f.realAbs fixedWeight α K s.sub (fun n _ => e.real n) expand

theorem Input.keptForm (e : Input x a N β) (s : Size x M U N) (inside : Inside x M U β)
    {c : ZMod F}
    (expand : ∀ m ∈ Icc M U, gate (c*a⁻¹) α m ≠ 0 → ∀ n ∈ Icc 1 N, β 1 n ≠ 0 →
      ((m*n:ℕ):ZMod F) = c → 256*Thin.Y x < (m:ℝ)*n → (m:ℝ)*n < x →
      (K (m*n):ℂ) = f.labelled fixedWeight (m*n)) :
    |rect (Icc M U) N (gate (c*a⁻¹) α) (fun n => (kept x (β 1) n).re) K| =
      ‖f.weighted (Rates.window s.min) N (truncate (Rates.cutoff (log x)) (β 1))
        (Double.Family.long (Icc M U) fixedWeight (gate (c*a⁻¹) α))‖ := by
  refine f.realAbs fixedWeight (gate (c*a⁻¹) α) K s.sub ?_ ?_
  · intro n _
    unfold kept
    split
    · exact e.real n
    simp
  intro m hm nz n hn ok
  have ne : β 1 n ≠ 0 := by
    intro b
    exact ok (by simp [kept,b])
  obtain ⟨l,r⟩ := inside m hm n ne
  exact expand m hm nz n hn ne (e.product nz ne) l r

theorem Input.unchanged (h : Marked.Height k (log x))
    (bound : ∀ n, ‖β 1 n‖ ≤ 1) :
    truncate (Rates.cutoff (log x)) (β 1) = β 1 := by
  funext n
  exact ite_eq_left ((bound n).trans (Rates.cutoffOne (rates h)))

/-- Supply only the arithmetic layout, the matching conditions and the
nonzero projection. The two coefficient estimates and all window facts
are derived from the actual nonsmooth inputs. -/
theorem Input.applied (e : Input x a N β) (s : Size x M U N) (inside : Inside x M U β)
    (h : Marked.Height k (log x)) (xp : 0 < x) (r : Square x M U α)
    {c : ZMod F} {L : ℝ} {z : ℤ}
    (g : Rates.layout (Rates.window s.min) f (log x) S L F R)
    (su : ∀ i ∈ f.outside, (g.shared i:ℝ) ≤ weight x*S)
    (sn : S*Rates.tolerance (log x) ≤ N) (qm : S*L*Rates.guard (log x) ≤ M)
    (A : Double.Targets g)
    (hit : Double.Hits (Rates.window s.min) f N (weight x) (kept x (β 1)))
    (outer : ∀ i ∈ f.outside, ‖fixedWeight i‖ ≤ credit x)
    (expand : ∀ m ∈ Icc M U, gate (c*a⁻¹) α m ≠ 0 → ∀ n ∈ Icc 1 N, β 1 n ≠ 0 →
      ((m*n:ℕ):ZMod F) = c → 256*Thin.Y x < (m:ℝ)*n → (m:ℝ)*n < x →
      (K (m*n):ℂ) = f.labelled fixedWeight (m*n))
    (zp : |(z:ℝ)| ≤ exp ((log x)^(0.1:ℝ)))
    (nonzero : ‖Double.projectedSum (Rates.window s.min) f (Rates.discard (log x)) N
      (Rates.height (log x) S L M) z (kept x (β 1))‖ ≤
      Double.reference N M S * (1/(2*limit x))) :
    |rect (Icc M U) N (gate (c*a⁻¹) α) (fun n => (kept x (β 1) n).re) K| ≤
      (M:ℝ)*N*factor x := by
  rw [e.keptForm s inside expand]
  exact Rates.applied (rates h) s.min g su (e.prepare h xp s g.sp sn)
    sn qm (s.max h xp) (s.short h) A hit _
    (fun i _ m _ => s.longSupport _ fixedWeight i m)
    (fun i hi => (r.gated (c*a⁻¹)).longEnergy s h xp i (outer i hi)) zp nonzero

#print axioms Input.applied
#print axioms Input.prepare
#print axioms Size.max
#print axioms Square.energy
#print axioms Size.sub
#print axioms Size.longSupport
#print axioms Square.longEnergy
#print axioms Input.form
#print axioms Input.keptForm
#print axioms Input.unchanged
end Gap287.G41.HB.Windows
end
