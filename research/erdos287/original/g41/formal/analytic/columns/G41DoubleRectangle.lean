import G41DoublePacket

/-! Sum each rotation exactly once, then open the square on the
enlarged rectangle. The result is a finite complex identity. -/
noncomputable section
namespace Gap287.G41.Double
open Gap287.G41.Projection
open scoped Classical
set_option maxHeartbeats 2400000

open Finset
namespace Packet
universe u
variable {T : Type u} (a : Packet T)

def term (j c z : ℤ) (i : T) :=
  if j = a.rotation i then a.weight i * individual a.p (a.row i) c z else 0

def line (j c z : ℤ) := ∑ i ∈ a.slots, a.term j c z i

def value (c z : ℤ) := ∑ j ∈ Ico 0 a.p.R, ‖a.line j c z‖^2

def cost := ∑ c ∈ a.C, ∑ z ∈ a.Z, a.smooth c z * a.value c z

def pair (i j : T) (c z : ℤ) :=
  if a.p.R ∣ a.diff i j then
    a.weight i * star (a.weight j) * dual a.p (a.row i) (a.row j) (a.split i j) c z
  else 0

def full (i j : T) :=
  ∑ c ∈ a.C, ∑ z ∈ a.Z, (a.smooth c z:ℂ) *
    dual a.p (a.row i) (a.row j) (a.split i j) c z

def signed := ∑ i ∈ a.slots, ∑ j ∈ a.slots,
  if a.p.R ∣ a.diff i j then a.weight i * star (a.weight j) * a.full i j else 0

theorem rotations {i j : T} (hi : i ∈ a.slots) (hj : j ∈ a.slots)
    {c : ℤ} (hc : c ∈ a.C) (z : ℤ) :
    (∑ b ∈ Ico 0 a.p.R, a.term b c z i * star (a.term b c z j)) = a.pair i j c z := by
  rw [sum_eq_single_of_mem _ (a.loc i hi)]
  · simp only [term,pair,a.same hi hj,ite_true]
    by_cases e : a.rotation i = a.rotation j
    · rw [ite_eq_left e,ite_eq_left e,star_mul]
      have k := individualPair (a.factor i hi j hj) (a.colour i hi j hj)
        (mul_ne_zero (a.non i hi) (a.cnz c hc)) z
      rw [← k]
      ring
    rw [ite_eq_right e,ite_eq_right e,star_zero,mul_zero]
  intro b _ hb
  rw [term,ite_eq_right hb,zero_mul]

theorem point {c : ℤ} (hc : c ∈ a.C) (z : ℤ) :
    (a.value c z:ℂ) = ∑ i ∈ a.slots, ∑ j ∈ a.slots, a.pair i j c z := by
  have sq (x : ℂ) : ((‖x‖^2:ℝ):ℂ) = x*star x := by
    simpa only [Complex.normSq_eq_norm_sq,Complex.star_def] using (Complex.mul_conj x).symm
  simp only [value,Complex.ofReal_sum,sq,line,star_sum,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  exact sum_congr rfl fun j hj => a.rotations hi hj hc z

theorem signedEq : (a.cost:ℂ) = a.signed := by
  let f (p : ℤ × ℤ) (q : T × T) :=
    (a.smooth p.1 p.2:ℂ)*a.pair q.1 q.2 p.1 p.2
  calc
    _ = ∑ x ∈ a.C ×ˢ a.Z, ∑ y ∈ a.slots ×ˢ a.slots, f x y := by
      simp only [cost,Complex.ofReal_sum,Complex.ofReal_mul,sum_product]
      apply sum_congr rfl
      intro c hc
      apply sum_congr rfl
      intro z _
      rw [a.point hc]
      simp only [mul_sum,f]
    _ = ∑ y ∈ a.slots ×ˢ a.slots, ∑ x ∈ a.C ×ˢ a.Z, f x y := sum_comm
    _ = _ := by
      simp only [sum_product,signed]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases e : a.p.R ∣ a.diff i j
      · simp only [f,pair,e,ite_true,full,mul_sum]
        apply sum_congr rfl
        intro c _
        apply sum_congr rfl
        intro z _
        ring
      simp [f,pair,e]

theorem costEq : a.cost = a.signed.re := by rw [← a.signedEq,Complex.ofReal_re]

theorem nonneg : 0 ≤ a.cost := by
  apply sum_nonneg
  intro c hc
  apply sum_nonneg
  intro z hz
  exact mul_nonneg (a.pos c hc z hz) (sum_nonneg fun _ _ => sq_nonneg _)

#print axioms rotations
#print axioms signedEq
#print axioms costEq
end Packet
end Gap287.G41.Double
