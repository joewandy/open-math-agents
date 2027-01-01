import G41ClassicalLift

/-! The zero term cancels exactly. For nonzero frequencies the moving
comparison contributes only a normalized Ramanujan sum. -/
noncomputable section
namespace Gap287.G41.Smooth
open Finset Erdos287 Erdos287.PairPrimeMoment
open scoped Classical
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

variable {f q t B a₀ b n d : ℕ} {A : ℤ}

def triple (f B : ℕ) (A : ℤ) (a₀ q t b n : ℕ) [NeZero f] [NeZero q] [NeZero t]
    (h : ℤ) : ℂ :=
  Kloosterman.reciprocalPhase q ((b:ℤ)*h) ((f*t*n:ℕ):ZMod q) *
    Kloosterman.reciprocalPhase f ((a₀:ℤ)*h) ((q*t*n:ℕ):ZMod f) *
    Kloosterman.reciprocalPhase t (A*h) ((B*f*q*n:ℕ):ZMod t)

variable [NeZero f] [NeZero q] [NeZero t]

theorem triple_zero (hn : ¬ n.Coprime (f*(q*t))) (B a₀ b : ℕ) (A h : ℤ) :
    triple f B A a₀ q t b n h = 0 := by
  unfold triple Kloosterman.reciprocalPhase
  split_ifs with u v z
  · have uq := (Nat.coprime_mul_iff_left.mp ((ZMod.isUnit_iff_coprime _ _).mp u)).2
    have uf := (Nat.coprime_mul_iff_left.mp ((ZMod.isUnit_iff_coprime _ _).mp v)).2
    have ut := (Nat.coprime_mul_iff_left.mp ((ZMod.isUnit_iff_coprime _ _).mp z)).2
    exact (hn (Nat.coprime_mul_iff_right.mpr ⟨uf,Nat.coprime_mul_iff_right.mpr ⟨uq,ut⟩⟩)).elim
  all_goals simp

theorem Good.triple_eq (g : Good f B A a₀ q t b) (hn : n.Coprime (f*(q*t))) (h : ℤ) :
    triple f B A a₀ q t b n h =
      char h (Good.fixedRoot f q t a₀ n) * char h (g.restRoot n) := by
  obtain ⟨a,c,e⟩ := g.inverses hn
  rw [char_split g.qt h (g.restRoot n),Good.restRoot,Equiv.apply_symm_apply]
  simp only [triple,Kloosterman.reciprocalPhase, (ZMod.isUnit_iff_coprime _ _).mpr a,
    (ZMod.isUnit_iff_coprime _ _).mpr c,(ZMod.isUnit_iff_coprime _ _).mpr e,
    ite_true,char,Good.fixedRoot,Int.cast_mul,Int.cast_natCast]
  have aux {k : ℕ} (x y : ZMod k) : (x * (h:ZMod k)) * y = (h:ZMod k)*(x*y) := by ring
  simp only [aux]
  ac_rfl

def Good.coef (g : Good f B A a₀ q t b) (n : ℕ) (h : ℤ) : ℂ :=
  ∑ z : ZMod (f*(q*t)), char h z * g.period n z

theorem Good.coef_eq (g : Good f B A a₀ q t b) (hn : n.Coprime (f*(q*t))) (h : ℤ) :
    g.coef n h = char h (Good.fixedRoot f q t a₀ n) *
      (char h (g.restRoot n) - meanChar (q*t) h) := by
  rw [← diff_transform g.full (Good.fixedRoot f q t a₀ n) (g.restRoot n) h,coef]
  apply sum_congr rfl
  intro z _
  rw [period,ite_eq_left hn]

theorem Good.coef_zero (g : Good f B A a₀ q t b) (n : ℕ) : g.coef n 0 = 0 := by
  by_cases hn : n.Coprime (f*(q*t))
  · rw [g.coef_eq hn,mean_zero]
    simp [char]
  simp [coef,period,hn]

theorem Good.delta (g : Good f B A a₀ q t b) (n : ℕ) {h : ℤ} (hh : h ≠ 0) :
    ‖g.coef n h - triple f B A a₀ q t b n h‖ ≤
      ((q*t).divisors.card:ℝ) * h.natAbs / (q*t).totient := by
  by_cases hn : n.Coprime (f*(q*t))
  · rw [g.coef_eq hn,g.triple_eq hn,mul_sub,sub_right_comm,sub_self,zero_sub,norm_neg,
      norm_mul,char_norm,one_mul]
    exact mean_bound _ _ hh
  rw [triple_zero hn]
  simp only [coef,period,hn,ite_false,mul_zero,sum_const_zero,sub_zero,norm_zero]
  positivity

theorem Good.period_budget (g : Good f B A a₀ q t b) (n : ℕ) :
    (∑ z : ZMod (f*(q*t)), ‖g.period n z‖) ≤ (f*(q*t):ℕ) * (2:ℝ) := by
  have lim (z : ZMod (f*(q*t))) : ‖g.period n z‖ ≤ 2 := by
    unfold period diff
    split
    · split
      · apply (norm_sub_le _ _).trans
        have phi : 1 ≤ ((q*t).totient:ℝ) := by
          exact_mod_cast (show 1 ≤ (q*t).totient from Nat.totient_pos.mpr (NeZero.pos _))
        have k : 1 / ((q*t).totient:ℝ) ≤ 1 := div_le_self zero_le_one phi
        unfold comparison
        split_ifs <;> simp only [norm_zero,norm_one,norm_div,Complex.norm_natCast] <;> linarith
      simp
    simp
  apply (sum_le_sum (fun z _ => lim z)).trans_eq
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]

#print axioms Good.triple_eq
#print axioms Good.coef_zero
#print axioms Good.delta
#print axioms Good.period_budget
end Gap287.G41.Smooth
end
