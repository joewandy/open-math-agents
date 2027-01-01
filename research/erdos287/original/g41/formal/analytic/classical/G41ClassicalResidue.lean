import G41ClassicalFirst

/-! The two correction phases of Smooth.md use only h/r modulo f*q.
The fresh auxiliary label in the Cauchy count need not be a unit. -/
noncomputable section
namespace Gap287.G41.Smooth
open Finset Erdos287 Erdos287.PairPrimeMoment Gap287.Signed
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
attribute [local irreducible] DICutoff.order

variable {R H : Finset ℕ} {A : ℤ} {r h Q m f q : ℕ} {K M N ε X U D C F : ℝ}
  {u : ℕ+} {S : Finset Cell}

theorem quotient_cast (d : m ∣ Q) (t : Row) (hr : t.1.Coprime Q) :
    ZMod.castHom d (ZMod m) (quotient Q t) = quotient m t := by
  have hc := congrArg (ZMod.castHom d (ZMod m)) (quotient_eq Q t hr)
  simp only [map_mul,map_natCast] at hc
  have hm : IsUnit (t.1:ZMod m) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.of_dvd_right d hr)
  change _ = (t.2:ZMod m) * (t.1:ZMod m)⁻¹
  rw [← hc, mul_assoc, ZMod.mul_inv_of_unit _ hm, mul_one]

/-- A bad r gives zero in the principal phase even at a nonunit input. -/
theorem phase_vanish (d : Q ∣ (u:ℕ)) (t : Row) (hr : ¬ t.1.Coprime Q)
    (p : Cell) (A : ℤ) : phase A u p t = 0 := by
  unfold phase typeIFirstPrincipalPhase
  split_ifs with h
  · have n : ¬ IsUnit (((u:ℕ)*p.2:ℕ) : ZMod (1^2*t.1*(p.1:ℕ))) := by
      intro e
      have c := (ZMod.isUnit_iff_coprime _ _).mp e
      have c' := Nat.Coprime.of_dvd_left (dvd_mul_of_dvd_left d p.2) c
      exact hr (Nat.Coprime.of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_left t.1 (1^2)) (p.1:ℕ)) c'.symm)
    exact ite_eq_right n
  rfl

def correction (m : ℕ) [NeZero m] (a : ℤ) (v : ℕ) (t : Row) : ℂ :=
  Kloosterman.reciprocalPhase m (a * t.2) ((t.1:ZMod m) * (v:ZMod m))

def fromClass [NeZero m] (d : m ∣ Q) (a : ℤ) (v : ℕ) (j : ZMod Q) : ℂ :=
  Kloosterman.reciprocalPhase m
    (((a : ZMod m) * ZMod.castHom d (ZMod m) j).val:ℤ) (v:ZMod m)

theorem correction_eq [NeZero m] (d : m ∣ Q) (a : ℤ) (v : ℕ) (t : Row)
    (hr : t.1.Coprime Q) :
    correction m a v t = fromClass d a v (quotient Q t) := by
  have hm := Nat.Coprime.of_dvd_right d hr
  have c := reciprocalPhase_mul_unit (ZMod.unitOfCoprime t.1 hm) (a*t.2) (v:ZMod m)
  simp only [ZMod.coe_unitOfCoprime,Int.cast_mul,Int.cast_natCast,mul_assoc] at c
  rw [fromClass,quotient_cast d t hr]
  exact c

theorem fromClass_norm [NeZero m] (d : m ∣ Q) (a : ℤ) (v : ℕ) (j : ZMod Q) :
    ‖fromClass d a v j‖ ≤ 1 := by
  unfold fromClass Kloosterman.reciprocalPhase
  split_ifs <;> simp only [Kloosterman.stdAddChar_norm,norm_zero,le_refl,zero_le_one]

variable [NeZero f] [NeZero q]

def external (f q : ℕ) [NeZero f] [NeZero q] (b a₀ : ℤ) (z : Cell → ℂ)
    (p : Cell) (j : ZMod (f*q)) : ℂ :=
  z p * fromClass (dvd_mul_left q f) b (f*p.1*p.2) j *
    fromClass (dvd_mul_right f q) a₀ (q*p.1*p.2) j

def corrected (R H : Finset ℕ) (A : ℤ) (u : ℕ+) (S : Finset Cell)
    (f q : ℕ) [NeZero f] [NeZero q] (b a₀ : ℤ) (a : Row → ℂ) (z : Cell → ℂ) : ℂ :=
  ∑ p ∈ S, ∑ t ∈ R ×ˢ H,
    z p * correction q b (f*p.1*p.2) t * correction f a₀ (q*p.1*p.2) t *
      (a t * phase A u p t)

theorem corrected_eq (d : f*q ∣ (u:ℕ)) (b a₀ : ℤ) (a : Row → ℂ) (z : Cell → ℂ) :
    corrected R H A u S f q b a₀ a z =
      first R H A u S (quotient (f*q)) a (external f q b a₀ z) := by
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro t _
  by_cases ht : t.1.Coprime (f*q)
  · rw [correction_eq (dvd_mul_left q f) _ _ _ ht,
      correction_eq (dvd_mul_right f q) _ _ _ ht]
    rfl
  simp only [phase_vanish d t ht p A, mul_zero]

/-- For each q, pay f*q outer residue classes and every original cell.
The principal inverse is taken at u*n modulo r*c by the pinned kernel. -/
theorem corrected_bound (box : Box R H A r h K) (d : f*q ∣ (u:ℕ))
    (b a₀ : ℤ) (a : Row → ℂ) (z : Cell → ℂ)
    (ha : ∀ t ∈ R ×ˢ H, ‖a t‖ ≤ M) (hz : ∀ p ∈ S, ‖z p‖ ≤ N)
    (hu : u ∈ posWin U) (g : Guard r h A ε X U D C F) (inside : Inside D C S) :
    ‖corrected R H A u S f q b a₀ a z‖ ^ 2 ≤
      S.card * ((f*q:ℕ):ℝ) * N^2 * totalCost r h A K M ε X U D C F := by
  rw [corrected_eq d]
  apply quotient_bound box _ _ ha _ hu g inside
  intro p hp j
  rw [external,norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fromClass_norm _ _ _ _)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (fromClass_norm _ _ _ _)).trans (hz p hp))

#print axioms quotient_cast
#print axioms phase_vanish
#print axioms correction_eq
#print axioms corrected_eq
#print axioms corrected_bound
end Gap287.G41.Smooth
end
