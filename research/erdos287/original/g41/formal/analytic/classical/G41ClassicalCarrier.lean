import G41ClassicalEntry
import G41ClassicalResidue

/-! Put the original weighted block in the order used for the second square. -/
noncomputable section
namespace Gap287.G41.Smooth
open Finset
open scoped Classical
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

def carry (S : Finset ℕ) : Finset ℕ+ := S.subtype (0 < ·)

theorem carry_mem {c : ℕ+} {S : Finset ℕ} : c ∈ carry S ↔ (c:ℕ) ∈ S :=
  Finset.mem_subtype

theorem carry_sum (S : Finset ℕ) (hp : ∀ n ∈ S, 0 < n) (g : ℕ → ℂ) :
    (∑ n ∈ S, g n) = ∑ c ∈ carry S, g (c:ℕ) :=
  (sum_subtype_of_mem g hp).symm

theorem carry_card {S : Finset ℕ} {m : ℕ} (h : S ⊆ Ico m (2*m)) :
    (carry S).card ≤ m := by
  have c : (carry S).card ≤ S.card :=
    card_le_card_of_injOn PNat.val (fun _ hx => carry_mem.mp hx) (fun _ _ _ _ h => PNat.coe_injective h)
  apply c.trans
  apply (card_le_card h).trans
  rw [Nat.card_Ico]
  omega

variable {ι : Type} {P : Block ι} {w : ℝ} {q c : ℕ+} {i : ℕ}

def Block.Valid.fpN (p : P.Valid w) : ℕ+ := ⟨P.f,p.fp⟩
def Block.Valid.bpN (p : P.Valid w) : ℕ+ := ⟨P.B,p.bp⟩

theorem Block.Valid.qmem (u : P.Valid w) (h : q ∈ carry P.Q) :
    P.d ≤ (q:ℕ) ∧ (q:ℕ) < 2*P.d := mem_Ico.mp (u.qs (carry_mem.mp h))

theorem Block.Valid.cmem (u : P.Valid w) (h : c ∈ carry P.S) :
    P.C ≤ (c:ℕ) ∧ (c:ℕ) < 2*P.C := mem_Ico.mp (u.cols (carry_mem.mp h))

theorem Block.Valid.imem (u : P.Valid w) (h : i ∈ P.I) :
    P.r ≤ i ∧ i < 2*P.r := mem_Ico.mp (u.rows h)

def Block.weight (P : Block ι) (ω : ℕ → ℂ) (q : ℕ+) (l : ι) (y : Cell) (i : ℕ) :=
  P.α q i * P.β q y.1 * P.γ q l * ω y.2

def Block.sweep (P : Block ι) (V : Finset ℕ) (g : ℕ+ → ι → Cell → ℕ → ℂ) :=
  ∑ q ∈ carry P.Q, ∑ l ∈ P.L q, ∑ y ∈ carry P.S ×ˢ V, ∑ i ∈ P.I, g q l y i

def Block.raw (P : Block ι) (ω ψ : ℕ → ℂ) (Y : ℕ) (q : ℕ+) (l : ι) (y : Cell) (i : ℕ) :=
  P.weight ω q l y i * ∑ m ∈ Icc 0 Y,
    ψ m * (entry P.f P.B P.A P.a₀ q (i*y.1) (P.b q l) (m*y.2):ℂ)

theorem Block.Valid.kernel (u : P.Valid w) (t : ℕ) :
    P.kernel t =
      ∑ q ∈ carry P.Q, ∑ l ∈ P.L q, ∑ c ∈ carry P.S, ∑ i ∈ P.I,
        P.α q i * P.β q c * P.γ q l *
          (entry P.f P.B P.A P.a₀ q (i*c) (P.b q l) t:ℂ) := by
  have qp : ∀ n ∈ P.Q, 0 < n :=
    fun _ h => u.dp.trans_le (mem_Ico.mp (u.qs h)).1
  have cp : ∀ n ∈ P.S, 0 < n :=
    fun _ h => u.cp.trans_le (mem_Ico.mp (u.cols h)).1
  rw [Block.kernel,carry_sum P.Q qp]
  apply sum_congr rfl
  intro q _
  simp_rw [carry_sum P.S cp,sum_comm (s := carry P.S) (t := P.L q)]
  rw [sum_comm (s := P.I) (t := P.L q)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem Block.Valid.expose (u : P.Valid w) (V : Finset ℕ) (ω ψ : ℕ → ℂ) (Y : ℕ) :
    (∑ m ∈ Icc 0 Y, ψ m * (∑ n ∈ V, ω n * P.kernel (m*n))) =
      P.sweep V (P.raw ω ψ Y) := by
  simp only [u.kernel,mul_sum,Block.sweep,sum_product,Block.raw,Block.weight]
  simp_rw [sum_comm (s := V) (t := carry P.Q),sum_comm (s := Icc 0 Y) (t := carry P.Q)]
  apply sum_congr rfl
  intro q _
  simp_rw [sum_comm (s := V) (t := P.L q),sum_comm (s := Icc 0 Y) (t := P.L q)]
  apply sum_congr rfl
  intro l _
  simp_rw [sum_comm (s := V) (t := carry P.S),sum_comm (s := Icc 0 Y) (t := carry P.S)]
  apply sum_congr rfl
  intro c _
  rw [sum_comm (s := Icc 0 Y) (t := V)]
  apply sum_congr rfl
  intro n _
  rw [sum_comm (s := Icc 0 Y) (t := P.I)]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun _ _ => by ring

#print axioms Block.Valid.kernel
#print axioms Block.Valid.expose
end Gap287.G41.Smooth
end
