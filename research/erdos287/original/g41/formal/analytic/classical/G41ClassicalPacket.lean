import G41ClassicalVariation
import G41ClassicalCarrier

/-! Match every frequency, including signs and nonunits, to the
three-phase sum already covered by the smooth-factor square. -/
noncomputable section
namespace Gap287.G41.Smooth
open Finset Real Erdos287 Erdos287.PairPrimeMoment
open scoped Classical FourierTransform SchwartzMap
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

def signNum (neg : Bool) (a : ℤ) := if neg then -a else a

theorem sign_abs (neg : Bool) (a : ℤ) : (signNum neg a).natAbs = a.natAbs := by
  cases neg <;> simp [signNum]

theorem sign_prod (neg : Bool) (a : ℤ) (h : ℕ) :
    signNum neg a * h = a * typeIFirstSignedFrequency neg h := by
  cases neg <;> simp [signNum,typeIFirstSignedFrequency]

theorem signed_phase (neg : Bool) (f B q : ℕ+) (A : ℤ) (a₀ b i h : ℕ)
    [NeZero i] (y : Cell) :
    correction q (signNum neg b) (f*y.1*y.2) (i,h) *
      correction f (signNum neg a₀) (q*y.1*y.2) (i,h) *
      phase (signNum neg A) (B*f*q) y (i,h) =
    triple f B A a₀ q (i*y.1) b y.2 (typeIFirstSignedFrequency neg h) := by
  have hp : 0 < i*(y.1:ℕ) := Nat.mul_pos (NeZero.pos i) y.1.pos
  have key (k v : ℕ) :
      (i:ZMod k) * ((v*y.1*y.2:ℕ):ZMod k) = ((v*(i*y.1)*y.2:ℕ):ZMod k) := by
    push_cast
    ring
  let ev (r n : ℕ) (a : ℤ) : ℂ := if u : 0 < r then
    have : NeZero r := ⟨u.ne'⟩
    Kloosterman.reciprocalPhase r a n else 0
  have z : phase (signNum neg A) (B*f*q) y (i,h) =
      ev (1^2*i*y.1) ((B:ℕ)*f*q*y.2) (signNum neg A*h) := rfl
  rw [z,one_pow,one_mul]
  simp only [correction,sign_prod,triple,key,ev,hp,dite_true]

def mixed (C : ℕ) (g : Bool → Option ℕ → ℂ) := ∑ neg : Bool, averaged C (g neg)

theorem mixed_sum {ι : Type} (C : ℕ) (S : Finset ι) (g : Bool → Option ℕ → ι → ℂ) :
    mixed C (fun neg a => ∑ x ∈ S, g neg a x) =
      ∑ x ∈ S, mixed C (fun neg a => g neg a x) := by
  rw [mixed]
  simp_rw [mixed]
  rw [sum_comm (s := S)]
  exact sum_congr rfl fun neg _ => (averaged_sum C S fun x a => g neg a x).symm

theorem mixed_bound {C : ℕ} (hp : 0 < C) (g : Bool → Option ℕ → ℂ)
    {T : ℝ} (b : ∀ neg a, ‖g neg a‖ ≤ T) :
    ‖mixed C g‖ ≤ 4 * T := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun neg _ => averaged_bound hp _ (b neg)).trans
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

variable {ι : Type} {P : Block ι} {w : ℝ} {i : ℕ}

def Block.rowCoeff (P : Block ι) (M : ℝ) (ψ : 𝓢(ℝ, ℂ)) (neg : Bool) (a : Option ℕ)
    (q : ℕ+) (t : Row) :=
  (exp M:ℂ) * P.α q t.1 * piece ψ (P.f*q*t.1) (typeIFirstSignedFrequency neg t.2) P.C a

def Block.cellCoeff (P : Block ι) (M : ℝ) (ω : ℕ → ℂ) (a : Option ℕ)
    (q : ℕ+) (l : ι) (y : Cell) :=
  (exp (-M):ℂ) * P.β q y.1 * P.γ q l * ω y.2 * cut P.C a y.1

def Block.Valid.tone (u : P.Valid w) (M : ℝ) (ψ : 𝓢(ℝ, ℂ)) (ω : ℕ → ℂ)
    (neg : Bool) (a : Option ℕ) (q : ℕ+) (l : ι) (y : Cell) (i h : ℕ) :=
  P.cellCoeff M ω a q l y *
    correction q (signNum neg (P.b q l)) (P.f*y.1*y.2) (i,h) *
    correction u.fpN (signNum neg P.a₀) (q*y.1*y.2) (i,h) *
    (P.rowCoeff M ψ neg a q (i,h) * phase (signNum neg P.A) (u.bpN*u.fpN*q) y (i,h))

theorem Block.Valid.tone_eq (u : P.Valid w) (M : ℝ) (ψ : 𝓢(ℝ, ℂ)) (ω : ℕ → ℂ)
    (neg : Bool) (a : Option ℕ) (q : ℕ+) (l : ι) (y : Cell) (i h : ℕ) [NeZero i] :
    u.tone M ψ ω neg a q l y i h =
      P.weight ω q l y i *
        (cut P.C a y.1 * piece ψ (P.f*q*i) (typeIFirstSignedFrequency neg h) P.C a) *
        triple u.fpN u.bpN P.A P.a₀ q (i*y.1) (P.b q l) y.2
          (typeIFirstSignedFrequency neg h) := by
  rw [← signed_phase]
  have one : (exp (-M):ℂ) * (exp M:ℂ) = 1 := by
    rw [← Complex.ofReal_mul,← exp_add,neg_add_cancel,exp_zero,Complex.ofReal_one]
  rw [← one_mul (P.weight ω q l y i),← one]
  unfold tone Block.weight Block.cellCoeff Block.rowCoeff
  dsimp only [fpN,PNat.val]
  ring

def Block.Valid.packet (u : P.Valid w) (M H : ℝ) (ψ : 𝓢(ℝ, ℂ)) (ω : ℕ → ℂ)
    (neg : Bool) (a : Option ℕ) (q : ℕ+) (l : ι) (y : Cell) (i : ℕ) :=
  ∑ h ∈ Icc 1 ⌊H⌋₊, u.tone M ψ ω neg a q l y i h

def Block.Valid.approx (u : P.Valid w) (M H : ℝ) (ψ : 𝓢(ℝ, ℂ)) (ω : ℕ → ℂ)
    (q : ℕ+) (l : ι) (y : Cell) (i : ℕ) :=
  mixed P.C (fun neg a => u.packet M H ψ ω neg a q l y i)

theorem Block.Valid.recombine (u : P.Valid w) (M H : ℝ) (ψ : 𝓢(ℝ, ℂ)) (ω : ℕ → ℂ)
    (q : ℕ+) (l : ι) (y : Cell) (i : ℕ) [NeZero i] (hc : y.1 ∈ carry P.S) :
    u.approx M H ψ ω q l y i = P.weight ω q l y i *
      frequencies ψ H u.fpN u.bpN P.A P.a₀ q (i*y.1) (P.b q l) y.2 := by
  have eq : P.f*((q:ℕ)*(i*y.1)) = P.f*q*i*y.1 := by ring
  unfold approx packet frequencies
  rw [mixed,mul_sum]
  apply sum_congr rfl
  intro neg _
  rw [← averaged_sum P.C _ (fun h a => u.tone M ψ ω neg a q l y i h),mul_sum]
  apply sum_congr rfl
  intro h _
  have arg : (u.fpN:ℕ)*((q:ℕ)*(i*y.1)) = P.f*q*i*y.1 := eq
  rw [arg,variation ψ _ _ u.cp (u.cmem hc).1 (u.cmem hc).2]
  simp_rw [u.tone_eq]
  simp only [averaged,← sum_mul,← mul_sum]
  ring

theorem Block.Valid.mixed_sweep (u : P.Valid w) (M H : ℝ) (ψ : 𝓢(ℝ, ℂ))
    (ω : ℕ → ℂ) (V : Finset ℕ) :
    P.sweep V (u.approx M H ψ ω) =
      mixed P.C (fun neg a => P.sweep V (u.packet M H ψ ω neg a)) := by
  simp only [Block.sweep,approx,mixed_sum]

theorem Block.Valid.packet_sweep (u : P.Valid w) (M H : ℝ) (ψ : 𝓢(ℝ, ℂ))
    (ω : ℕ → ℂ) (V : Finset ℕ) (neg : Bool) (a : Option ℕ) :
    P.sweep V (u.packet M H ψ ω neg a) =
      ∑ q ∈ carry P.Q, ∑ l ∈ P.L q, corrected P.I (Icc 1 ⌊H⌋₊)
        (signNum neg P.A) (u.bpN*u.fpN*q) (carry P.S ×ˢ V) u.fpN q
        (signNum neg (P.b q l)) (signNum neg P.a₀)
        (P.rowCoeff M ψ neg a q) (P.cellCoeff M ω a q l) := by
  simp only [Block.sweep,packet,tone,corrected,sum_product]
  rfl

#print axioms signed_phase
#print axioms Block.Valid.recombine
#print axioms Block.Valid.packet_sweep
end Gap287.G41.Smooth
end
