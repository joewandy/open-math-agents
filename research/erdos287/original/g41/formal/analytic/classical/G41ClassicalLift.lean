import G41ClassicalEntry
import G41ClassicalSplit

/-! Lift a centred product test to a function on the complete residue
ring. A nonunit short factor makes both original terms vanish. -/
noncomputable section
namespace Gap287.G41.Smooth
open Finset Erdos287 Erdos287.PairPrimeMoment
open scoped Classical
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false

variable {f q t B a₀ b n d : ℕ} {A : ℤ}

theorem Good.qt (g : Good f B A a₀ q t b) : q.Coprime t :=
  (Nat.coprime_mul_iff_left.mp g.main).2

theorem Good.ft (g : Good f B A a₀ q t b) : f.Coprime t :=
  (Nat.coprime_mul_iff_left.mp g.main).1

theorem Good.full (g : Good f B A a₀ q t b) : f.Coprime (q*t) :=
  Nat.coprime_mul_iff_right.mpr ⟨g.fq,g.ft⟩

theorem Good.inverses (g : Good f B A a₀ q t b) (h : n.Coprime (f*(q*t))) :
    (q*t*n).Coprime f ∧ (f*t*n).Coprime q ∧ (B*f*q*n).Coprime t := by
  obtain ⟨hf,v⟩ := Nat.coprime_mul_iff_right.mp h
  obtain ⟨hq,ht⟩ := Nat.coprime_mul_iff_right.mp v
  exact ⟨Nat.coprime_mul_iff_left.mpr ⟨g.full.symm,hf⟩,
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨g.fq,g.qt.symm⟩,hq⟩,
    Nat.coprime_mul_iff_left.mpr ⟨by rw [mul_assoc]; exact Nat.coprime_mul_iff_left.mpr ⟨g.den,g.main⟩,ht⟩⟩

theorem Good.bad (g : Good f B A a₀ q t b) (hn : ¬ n.Coprime (f*(q*t))) (m : ℕ) :
    entry f B A a₀ q t b (m*n) = 0 := by
  have fix (h : m*n ≡ a₀ [MOD f]) : n.Coprime f :=
    (Nat.coprime_mul_iff_left.mp (Nat.coprime_iff_gcd_eq_one.mpr
      (h.gcd_eq.trans g.fixed.gcd_eq_one))).2
  have cmp : ¬ (m*n ≡ a₀ [MOD f] ∧ (m*n).Coprime (q*t)) := fun h =>
    hn (Nat.coprime_mul_iff_right.mpr ⟨fix h.1,(Nat.coprime_mul_iff_left.mp h.2).2⟩)
  have act : ¬ (m*n ≡ a₀ [MOD f] ∧ m*n ≡ b [MOD q] ∧ ((B*(m*n):ℕ):ℤ) ≡ A [ZMOD t]) := by
    rintro ⟨f₀,q₀,t₀⟩
    have nq := (Nat.coprime_mul_iff_left.mp (Nat.coprime_iff_gcd_eq_one.mpr
      (q₀.gcd_eq.trans g.residue.gcd_eq_one))).2
    have un : IsUnit (A:ZMod t) := by
      have a := (ZMod.isUnit_iff_coprime _ _).mpr g.num
      rcases A.natAbs_eq with e|e
      · rw [e,Int.cast_natCast]
        exact a
      rw [e,Int.cast_neg,Int.cast_natCast]
      exact a.neg
    rw [← (ZMod.intCast_eq_intCast_iff _ _ _).mpr t₀,Int.cast_natCast,
      ZMod.isUnit_iff_coprime] at un
    have nt := (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp un).2).2
    exact hn (Nat.coprime_mul_iff_right.mpr ⟨fix f₀,Nat.coprime_mul_iff_right.mpr ⟨nq,nt⟩⟩)
  rw [entry,ite_eq_right act,ite_eq_right cmp,sub_zero]

theorem split_sub (e : q.Coprime t) {y : ZMod (q*t)} {m : ℕ}
    (v : (f:ZMod (q*t))*y = m) :
    ((f*t:ℕ):ZMod q)*(splitArg e y).1 = m ∧ ((f*q:ℕ):ZMod t)*(splitArg e y).2 = m := by
  have r := congrArg (ZMod.chineseRemainder e) v
  rw [map_mul,map_natCast,map_natCast] at r
  have a := congrArg Prod.fst r
  have b₀ := congrArg Prod.snd r
  simp only [Prod.fst_mul,Prod.snd_mul,Prod.fst_natCast,Prod.snd_natCast] at a b₀
  change ((f*t:ℕ):ZMod q)*((t:ZMod q)⁻¹*(ZMod.chineseRemainder e y).1) = _ ∧
    ((f*q:ℕ):ZMod t)*((q:ZMod t)⁻¹*(ZMod.chineseRemainder e y).2) = _
  constructor
  · rw [Nat.cast_mul,mul_assoc,← mul_assoc (t:ZMod q),ZMod.coe_mul_inv_eq_one _ e.symm,
      one_mul,a]
  rw [Nat.cast_mul,mul_assoc,← mul_assoc (q:ZMod t),ZMod.coe_mul_inv_eq_one _ e,one_mul,b₀]

theorem solve_inv {x y : ZMod d} (e : n.Coprime d) :
    (n:ZMod d)*x = y ↔ x = y*(n:ZMod d)⁻¹ := by
  constructor
  · intro h
    rw [← h,mul_comm (n:ZMod d),mul_assoc,ZMod.coe_mul_inv_eq_one _ e,mul_one]
  intro h
  rw [h,mul_comm (n:ZMod d),mul_assoc,ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr e),
    mul_one]

theorem solve_nat {m r : ℕ} {x : ZMod d} (eq : (r:ZMod d)*x = m)
    (e : (r*n).Coprime d) (a : ℕ) :
    m*n ≡ a [MOD d] ↔ x = (a:ZMod d)*((r*n:ℕ):ZMod d)⁻¹ := by
  rw [← solve_inv e,← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul,← eq]
  ring

def Good.fixedRoot (f q t a₀ n : ℕ) : ZMod f :=
  (a₀:ZMod f)*((q*t*n:ℕ):ZMod f)⁻¹

def Good.restRoot (g : Good f B A a₀ q t b) (n : ℕ) : ZMod (q*t) :=
  (splitArg g.qt).symm ((b:ZMod q)*((f*t*n:ℕ):ZMod q)⁻¹,
    (A:ZMod t)*((B*f*q*n:ℕ):ZMod t)⁻¹)

variable [NeZero f] [NeZero q] [NeZero t]

def Good.period (g : Good f B A a₀ q t b) (n : ℕ) (z : ZMod (f*(q*t))) : ℂ :=
  if n.Coprime (f*(q*t)) then diff (Good.fixedRoot f q t a₀ n) (g.restRoot n)
    (splitArg g.full z) else 0

omit [NeZero f] in
theorem Good.period_nat (g : Good f B A a₀ q t b) (n m : ℕ) :
    g.period n m = (entry f B A a₀ q t b (m*n):ℂ) := by
  by_cases hn : n.Coprime (f*(q*t))
  · obtain ⟨a,c,e⟩ := g.inverses hn
    obtain ⟨fx,z⟩ := splitArg_nat g.full m
    obtain ⟨l,r⟩ := split_sub g.qt z
    have x := solve_nat fx a a₀
    have y := solve_nat l c b
    let p := splitArg g.full (m:ZMod (f*(q*t)))
    have v : ((B*(m*n):ℕ):ℤ) ≡ A [ZMOD t] ↔
        (splitArg g.qt p.2).2 = (A:ZMod t)*((B*f*q*n:ℕ):ZMod t)⁻¹ := by
      rw [← solve_inv e,← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,
        Nat.cast_mul,Nat.cast_mul,← r,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
      unfold p
      ring
    have root : (m*n ≡ b [MOD q] ∧ ((B*(m*n):ℕ):ℤ) ≡ A [ZMOD t]) ↔ p.2 = g.restRoot n := by
      rw [y,v,restRoot,Equiv.eq_symm_apply]
      rw [Prod.ext_iff]
    have co : (m*n).Coprime (q*t) ↔ IsUnit p.2 := by
      have nf := (Nat.coprime_mul_iff_right.mp hn).2
      rw [Nat.coprime_mul_iff_left,and_iff_left nf,← ZMod.isUnit_iff_coprime,← z,
        IsUnit.mul_iff,and_iff_right ((ZMod.isUnit_iff_coprime _ _).mpr g.full)]
    rw [period,ite_eq_left hn,entry]
    simp only [root,x,co]
    change diff (Good.fixedRoot f q t a₀ n) (g.restRoot n) p =
      (((if p.1 = Good.fixedRoot f q t a₀ n ∧ p.2 = g.restRoot n then 1 else 0) -
        (if p.1 = Good.fixedRoot f q t a₀ n ∧ IsUnit p.2 then 1/((q*t).totient:ℝ)
         else 0):ℝ):ℂ)
    by_cases hv : p.1 = Good.fixedRoot f q t a₀ n <;>
      simp [diff,comparison,hv,apply_ite (Complex.ofReal)]
  rw [period,ite_eq_right hn,g.bad hn,Complex.ofReal_zero]

#print axioms Good.bad
#print axioms split_sub
#print axioms Good.period_nat
end Gap287.G41.Smooth
end
