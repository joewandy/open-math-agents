import G41HBProfile

/-! Recover both panel endpoints from the exact product relation
r = a*(b*d). Every complementary label used by the estimate occurs in
some active term. Repeated labels are allowed on either side. -/
noncomputable section
namespace Gap287.G41.HB.Dilated
open Finset Real Gap287.G41.Double Detector Detector.Chart Detector.Sheet
open scoped Classical
set_option maxHeartbeats 3200000

variable {I J A B Y Z : Type} {F N k d : ℕ} {x Q S R L y : ℝ} {o : Bars (log x)}
    {α : ℤ} {f : Double.Family I J} {p : Plans f α A Y B Z}

structure Ends (o : Bars (log x)) (p : Plans f α A Y B Z) : Prop where
  left : ∀ a ∈ f.outside, ∀ u ∈ p.left.remaining a,
    exp o.ε ≤ p.left.d a u ∧ ∃ j ∈ f.inside a, p.left.fixed a j = u
  right : ∀ a ∈ f.outside, ∀ u ∈ p.right.remaining a,
    exp o.ε ≤ p.right.d a u ∧ ∃ j ∈ f.inside a, p.right.fixed a j = u

theorem dyad_log {u : ℕ} (a : Dyadic y u) :
    y ≤ log u ∧ log u ≤ log 2 + y := by
  have up : (0:ℝ) < u := (exp_pos y).trans_le a.1
  have l := log_le_log (exp_pos y) a.1
  have r := log_le_log up a.2
  rw [log_exp] at l
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at r
  exact ⟨l,r⟩

theorem between {a b t r : ℕ} (h : Marked.Height k (log x))
    (g : Binding.Profile o Q S R L N) (rp : 0 < r)
    (size : R ≤ r ∧ (r:ℝ) ≤ 2*R) (eq : r = a*(b*t)) (ad : Dyadic y a)
    (dt : Dyadic o.ε t) :
    leftEnd o N y ≤ b ∧ (b:ℝ) ≤ rightEnd o N y := by
  have ap : (0:ℝ) < a := (exp_pos y).trans_le ad.1
  have tp : (0:ℝ) < t := (exp_pos _).trans_le dt.1
  have bp : (0:ℝ) < b := by
    apply Nat.cast_pos.mpr
    by_contra! z
    have bad := Nat.eq_zero_of_le_zero z
    rw [eq,bad,zero_mul,mul_zero] at rp
    exact (lt_irrefl 0) rp
  have l := log_le_log g.rp size.1
  have u := log_le_log (Nat.cast_pos.mpr rp) size.2
  rw [log_mul (by norm_num) g.rp.ne'] at u
  have a₀ := dyad_log ad
  have d₀ := dyad_log dt
  have val : log r = log a + (log b + log t) := by
    rw [eq,Nat.cast_mul,Nat.cast_mul,log_mul ap.ne' (by positivity),log_mul bp.ne' tp.ne']
  rw [← log_le_log_iff (by unfold leftEnd; positivity) bp,
    ← log_le_log_iff bp (by unfold rightEnd; positivity)]
  unfold leftEnd rightEnd thickness Bars.NR
  rw [log_exp,log_exp]
  constructor <;> linarith only [g.column,l,u,val,a₀.1,a₀.2,d₀.1,d₀.2,
    Rates.large (Windows.rates h),log_two_lt_d9]

theorem Ends.edged {β : ℕ → ℂ} (a : Ends o p) (h : Marked.Height k (log x))
    (g : Binding.Profile o Q S R L N) (e : Ranges p F S R (log x) d)
    (ch : Binding.Chosen o p) (z : Binding.Outer o Q S p)
    (spread : ∀ n, β n ≠ 0 → (N:ℝ)/exp ((log x)^(0.05:ℝ)) ≤ n ∧ n ≤ N) :
    Binding.Edged o N β p := by
  refine ⟨by unfold lowEnd; positivity,?_,fun _ _ ne => (spread _ ne).1,?_,?_⟩
  · exact div_le_self (Nat.cast_nonneg _)
      (one_le_exp (rpow_nonneg (zero_le_one.trans h.vp) _))
  · intro i hi u hu
    obtain ⟨hd,j,hj,rfl⟩ := a.left _ hi _ hu
    exact between h g (f.atom i j).rp (e.inner _ hi _ hj)
      (p.left.product _ hi _ hj) (ch.left _ (p.left.mem _ hi _ hj).1)
      ⟨hd,z.left _ hi _ hu⟩
  intro i hi u hu
  obtain ⟨hd,j,hj,rfl⟩ := a.right _ hi _ hu
  exact between h g (f.atom i j).rp (e.inner _ hi _ hj)
    (p.right.product _ hi _ hj) (ch.right _ (p.right.mem _ hi _ hj).1)
    ⟨hd,z.right _ hi _ hu⟩

#print axioms dyad_log
#print axioms between
#print axioms Ends.edged
end Gap287.G41.HB.Dilated
end
