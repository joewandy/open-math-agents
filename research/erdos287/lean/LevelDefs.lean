import FiveActual

/-! The interval, grid, and short prescription. The two arithmetic conditions
on D are enough even if D is not given by a formula. -/

noncomputable section
namespace Gap287.G23.LevelClear
open Finset Five Real
open scoped Classical

def lo (N : ℕ) (u : ℝ) : ℕ := ⌊(1/3 - 0.01/u)*N⌋₊
def interval (N : ℕ) (u : ℝ) := Icc (lo N u) N
def cap (N : ℕ) (u : ℝ) := ⌊N / cutoff (log N) u⌋₊
def enlarged (N D : ℕ) (u : ℝ) := Nat.lcm D (Nat.lcmUpto (cap N u))
def small (N : ℕ) := Nat.lcmUpto ⌊(N:ℝ)^(0.667:ℝ)⌋₊

structure Basis (N D : ℕ) (u : ℝ) : Prop where
  scale : Scale (log N) u
  pos : 0 < D
  contains : small N ∣ D
  gap : ∀ p : ℕ, p.Prime → Nat.log p N ≤ D.factorization p + 17

def active (N D p j : ℕ) := p^j ≤ N ∧ ¬ p^j ∣ D

def short (N D : ℕ) (u : ℝ) (n : ℕ) :=
  lo N u ≤ n ∧ n ≤ N ∧ ∃ p e : ℕ,
    (p.Prime ∧ active N D p (e+1) ∧ (N:ℝ) < cutoff (log N) u*((p^(e+1):ℕ):ℝ)) ∧
    p^(e+1) ∣ n

def fixed (N D : ℕ) (u : ℝ) (Z : ℕ → Prop) :=
  (interval N u).filter fun n => short N D u n ∧ ¬ Z n

def grid (M : ℕ) (S : Finset ℕ) : Prop :=
  ∃ z : ℤ, (M:ℚ) * (∑ n ∈ S, 1/(n:ℚ)) = (z:ℚ)

structure Prescription (N D : ℕ) (u : ℝ) (Z : ℕ → Prop) : Prop where
  omitted : ∀ n, Z n → short N D u n
  cover : ∀ n, short N D u n → short N D u (n+1) → ¬ Z n ∨ ¬ Z (n+1)
  integral : grid (enlarged N D u) (fixed N D u Z)

structure Extension (N D : ℕ) (u : ℝ) (Z : ℕ → Prop) (S : Finset ℕ) : Prop where
  inside : S ⊆ interval N u
  integral : grid D S
  meets : ∀ n, lo N u ≤ n → n+1 ≤ N → n ∈ S ∨ n+1 ∈ S
  keeps : ∀ n, short N D u n → (n ∈ S ↔ ¬ Z n)
  ends : ∀ n ∈ interval N u, (n = lo N u ∨ n = N) → (n ∈ S ↔ ¬ Z n)
  preserves : ∀ n ∈ interval N u, (n ∣ D ∨ ¬ 2 ∣ n) → (n ∈ S ↔ ¬ Z n)

variable {N D p e n : ℕ} {u : ℝ} {Z : ℕ → Prop}

theorem Prescription.compatible (data : Prescription N D u Z) (h : Actual N p e u) :
    h.level.Compatible (active N D) Z := ⟨data.omitted,data.cover⟩

theorem Prescription.free (safe : ∀ n, short N D u n → ¬ short N D u (n+1)) :
    Prescription N D u (short N D u) := by
  refine ⟨fun _ h => h,fun n hn _ => Or.inr (safe n hn),0,?_⟩
  simp [fixed]

theorem Basis.N_big (b : Basis N D u) : (10:ℝ) ≤ N := by
  have np : N ≠ 0 := by
    intro eq
    have pos := b.scale.lp
    rw [eq,Nat.cast_zero,log_zero] at pos
    exact lt_irrefl _ pos
  have high := b.scale.large
  unfold ell at high
  linarith only [high,log_le_sub_one_of_pos b.scale.lp,
    log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero np) : (0:ℝ) < N)]

theorem Basis.lo_pos (b : Basis N D u) : 0 < lo N u := by
  have low : (1:ℝ)/4 ≤ 1/3-0.01/u := by
    have hi : 0.01/u ≤ 0.01 := (div_le_iff₀ b.scale.up).mpr (by linarith [b.scale.min])
    linarith
  refine Nat.le_floor ?_
  have le := mul_le_mul_of_nonneg_right low (Nat.cast_nonneg N)
  push_cast
  linarith only [le,b.N_big]

end Gap287.G23.LevelClear
end
