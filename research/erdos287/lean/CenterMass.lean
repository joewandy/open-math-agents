import CenterLow
import FourierInversion

/-!
Exact rational central masses. The quantitative statement counts all
representations among the 2^|A| subsets. The selected sets consist of
denominators, each used at most once.
-/

noncomputable section
namespace Gap287.G23.Center

open Finset Real
open scoped Classical


def representations (A : Finset ℕ) (x : ℚ) :=
  A.powerset.filter (fun W => mass W = x)

variable {A W : Finset ℕ} {k : ℤ} {x : ℚ} {Q N : ℕ}

theorem residue_hit (dvd : ∀ n ∈ W, n ∣ Q)
    (grid : (Q:ℚ)*x = k) (hit : mass W = x) :
    ∑ n ∈ W, residue Q n = (k:ZMod Q) := by
  have eq := mass_scaled dvd
  rw [hit,grid] at eq
  have int : k = ∑ n ∈ W, ((Q/n:ℕ):ℤ) := by exact_mod_cast eq
  rw [int,Int.cast_sum]
  simp only [residue,Int.cast_natCast]

theorem witnesses_exact [NeZero Q] (dvd : ∀ n ∈ A, n ∣ Q)
    (cap : mass A < 1) (grid : (Q:ℚ)*x = k) (lo : 0 ≤ x) (hi : x ≤ mass A) :
    Rect.witnesses A (residue Q) (k:ZMod Q) = representations A x := by
  ext W
  simp only [Rect.witnesses,representations,mem_filter,mem_powerset]
  exact and_congr_right fun sub => ⟨exact_hit dvd cap grid lo hi sub,
    residue_hit (fun n h => dvd n (sub h)) grid⟩

theorem probability [NeZero Q] (np : 0 < N)
    (dvd : ∀ n ∈ A, n ∣ Q) (large : ∀ n ∈ A, N ≤ 4*n)
    (cap : mass A < 1) (grid : ∃ k : ℤ, (Q:ℚ)*x = k)
    (lo : 0 ≤ x) (hi : x ≤ mass A)
    (near : |(mass A:ℝ)/2 - (x:ℝ)| ≤ 4/(N:ℝ)) :
    (1 - tail Q N A) / Q ≤ (#(representations A x):ℝ) / 2^#A := by
  obtain ⟨k,g⟩ := grid
  have qp : (0:ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have h := sum_lower np dvd large g near
  rw [Rect.inversion,witnesses_exact dvd cap g lo hi] at h
  have eq : (Q:ℂ) * #(representations A x) / 2^#A =
      (((Q:ℝ) * #(representations A x) / 2^#A : ℝ):ℂ) := by push_cast; rfl
  rw [eq,Complex.ofReal_re] at h
  rw [div_le_iff₀ qp,div_mul_eq_mul_div,mul_comm _ (Q:ℝ)]
  exact h

theorem central [NeZero Q] (np : 0 < N)
    (dvd : ∀ n ∈ A, n ∣ Q) (large : ∀ n ∈ A, N ≤ 4*n)
    (cap : mass A < 1) (grid : ∃ k : ℤ, (Q:ℚ)*x = k)
    (lo : 0 ≤ x) (hi : x ≤ mass A)
    (near : |(mass A:ℝ)/2 - (x:ℝ)| ≤ 4/(N:ℝ)) (small : tail Q N A < 1) :
    ∃ W ⊆ A, mass W = x := by
  have qp : (0:ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have h := (div_pos (sub_pos.mpr small) qp).trans_le
    (probability np dvd large cap grid lo hi near)
  have live : (representations A x).Nonempty := by
    by_contra fail
    rw [not_nonempty_iff_eq_empty.mp fail,card_empty,Nat.cast_zero,zero_div] at h
    exact (lt_irrefl _ h)
  obtain ⟨W,hw⟩ := live
  obtain ⟨inside,hit⟩ := mem_filter.mp hw
  exact ⟨W,mem_powerset.mp inside,hit⟩

theorem exact_mass {Q N : ℕ} [NeZero Q] {A : Finset ℕ} {x : ℚ}
    (big : 100 ≤ N) (data : ∀ n ∈ A, n ∣ Q ∧ N ≤ 4*n ∧ n ≤ N)
    (cap : mass A < 1) (grid : ∃ k : ℤ, (Q:ℚ)*x = k)
    (lo : 0 ≤ x) (hi : x ≤ mass A)
    (near : |(mass A:ℝ)/2 - (x:ℝ)| ≤ 4/(N:ℝ)) (small : tail Q N A < 1) :
    ∃ W ⊆ A, mass W = x :=
  central (by omega) (fun n h => (data n h).1) (fun n h => (data n h).2.1)
    cap grid lo hi near small

#print axioms residue_hit
#print axioms witnesses_exact
#print axioms probability
#print axioms central
#print axioms exact_mass
end Gap287.G23.Center
end
