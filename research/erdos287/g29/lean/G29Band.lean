import G29Rows
import MassWindow

/-! New exclusions for the original ordered sums. The quantified hypothesis
on every set is exact mass one. No assumption on the first term is made.
The final passage to an ordered gap follows the pattern of G28Gap. -/
namespace Gap287.G29
open Finset Real G23.RenewRow
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

variable {M z : ℕ}

/-- A specific missed pair, including the assertion that both sites are internal. -/
def Hole (M z : ℕ) : Prop := z+1 ≤ M ∧ ∀ S : Finset ℕ, mass S = 1 →
  (∀ n ∈ S, 0 < n ∧ n ≤ M) → (∃ a ∈ S, a < z) ∧ z ∉ S ∧ z+1 ∉ S

theorem from_pair (lo : z+1 ≤ M) (small : 1000000000*M ≤ 2718281828*(z+1))
    (h : Omitted M z) (h' : Omitted M (z+1)) : Hole M z := by
  refine ⟨lo, fun S one bd => ⟨?_, h S one bd, h' S one bd⟩⟩
  by_contra! high
  have incl : S ⊆ Ioc (z+1) M := by
    intro n hn
    have a : n ≠ z := fun e => h S one bd (e ▸ hn)
    have b : n ≠ z+1 := fun e => h' S one bd (e ▸ hn)
    exact mem_Ioc.mpr ⟨by have := high n hn; omega, (bd n hn).2⟩
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1 / (n : ℝ))
    incl (fun _ _ _ => by positivity)
  have hmass : 1 ≤ log (M:ℝ) - log (↑(z+1 : ℕ):ℝ) :=
    one.ge.trans (hs.trans (window (Nat.succ_pos z) lo))
  have hz : (0:ℝ) < ↑(z+1 : ℕ) := by positivity
  have hm : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have bound : 1000000000*(M:ℝ) ≤ 2718281828*↑(z+1 : ℕ) := by exact_mod_cast small
  apply hmass.not_gt
  rw [← log_div hm.ne' hz.ne', log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hz]
  linarith only [bound, mul_lt_mul_of_pos_right exp_one_gt_d9 hz]

/-- One more multiple than the unique-largest-power argument permits.
Twice the power is unavailable, and then the power itself is unavailable. -/
theorem binary {n : ℕ} (hn : 0 < n) (hm : M < 3*2^n) : Omitted M (2^n) := by
  intro S one bd hit
  have pos := fun i hi => (bd i hi).1
  have hi : ∀ i ∈ S, i < 2^(n+1)*(1+1) := by
    intro i h
    rw [pow_succ]
    have := (bd i h).2
    omega
  have ban := absent one pos Nat.prime_two (Nat.succ_pos n) hi (by decide)
  have uniq (i : ℕ) (h : i ∈ S) (hd : 2^n ∣ i) : i = 2^n := by
    obtain ⟨j,rfl⟩ := hd
    have lt : 2^n*j < 2^n*3 := by rw [mul_comm _ 3]; exact (bd _ h).2.trans_lt hm
    have : j < 3 := Nat.lt_of_mul_lt_mul_left lt
    interval_cases j
    · simpa using (pos _ h).ne'
    · simp
    · exact (ban _ h (by rw [pow_succ])).elim
  have only : S.filter (fun i => 2^n ∣ i) = {2^n} := by
    ext i
    simp only [mem_filter,mem_singleton]
    exact ⟨fun hi => uniq i hi.1 hi.2, fun e => e.symm ▸ ⟨hit,dvd_refl _⟩⟩
  have hdiv := row_dvd (D := 1) one pos Nat.prime_two hn (fun i hi hd => by
    rw [uniq i hi hd,Nat.div_self (by positivity : 0 < 2^n)])
  rw [only, sum_singleton, Nat.div_self (by positivity : 0 < 2^n)] at hdiv
  exact (by decide : ¬2 ∣ (1:ℕ)/1) hdiv

theorem mersenne_band {n : ℕ} (hn : 4 ≤ n) (hp : Nat.Prime (2^n-1))
    (lo : 2^n ≤ M) (hi : 1000000000*M ≤ 2718281828*2^n) :
    Hole M (2^n-1) := by
  have big : 16 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn
  have side : Omitted M (2^n-1) := by
    intro S one bd h
    have bound : ∀ i ∈ S, i < (2^n-1)^1 * (2+1) := by
      intro i hit
      rw [pow_one]
      have := (bd _ hit).2
      omega
    exact absent one (fun i hi => (bd i hi).1) hp (by decide : 0 < (1:ℕ)) bound
      (by rw [show 2 * Nat.factorial 2 = 4 by decide]; omega) _ h (by rw [pow_one])
  have eq : 2^n-1+1 = 2^n := by omega
  exact from_pair (by omega) (by rw [eq]; exact hi) side (by rw [eq]; exact binary (by omega) (by omega))

def z₁ := 6170*d
def z₂ := 10620*r
def z₃ := 11186*r

theorem first (lo : z₁+1 ≤ M) (hi : M < 14561*p) : Hole M z₁ := by
  refine from_pair lo ?_ (block_d ?_ (dvd_mul_left _ _)) (block_p hi ?_)
  · exact le_trans (Nat.mul_le_mul_left _ hi.le) (by decide +kernel)
  · exact lt_of_lt_of_le hi (by decide +kernel)
  · rw [show z₁+1 = 6171*p by decide +kernel]; exact dvd_mul_left _ _

theorem second (lo : z₂+1 ≤ M) (hi : M < 14561*d) : Hole M z₂ := by
  refine from_pair lo ?_ (block_r ?_ (dvd_mul_left _ _)) (block_d hi ?_)
  · exact le_trans (Nat.mul_le_mul_left _ hi.le) (by decide +kernel)
  · exact lt_of_lt_of_le hi (by decide +kernel)
  · rw [show z₂+1 = 10621*d by decide +kernel]; exact dvd_mul_left _ _

theorem third (lo : z₃+1 ≤ M) (hi : M < 14557*s) : Hole M z₃ := by
  refine from_pair lo ?_ (block_r ?_ (dvd_mul_left _ _)) (block_s hi ?_)
  · exact le_trans (Nat.mul_le_mul_left _ hi.le) (by decide +kernel)
  · exact lt_of_lt_of_le hi (by decide +kernel)
  · rw [show z₃+1 = 11187*s by decide +kernel]; exact dvd_mul_left _ _

theorem wide (lo : 6170*d < M) (hi : M < 14561*d) : ∃ z, Hole M z := by
  rcases lt_or_ge M (14561*p) with h|h
  · exact ⟨_,first lo h⟩
  · exact ⟨_,second (le_trans (by decide +kernel : z₂+1 ≤ 14561*p) h) hi⟩

theorem triple (lo : z₃+1 ≤ M) (hi : M < 14557*s) :
    z₁+1 < z₂ ∧ z₂+1 < z₃ ∧ Hole M z₁ ∧ Hole M z₂ ∧ Hole M z₃ :=
  ⟨by decide +kernel, by decide +kernel,
   first (le_trans (by decide +kernel : z₁+1 ≤ z₃+1) lo)
     (hi.trans_le (by decide +kernel)),
   second (le_trans (by decide +kernel : z₂+1 ≤ z₃+1) lo)
     (hi.trans_le (by decide +kernel)), third lo hi⟩

theorem gap {S : Finset ℕ} (h : Hole M z) (sub : S ⊆ Icc 2 M) (last : M ∈ S)
    (one : mass S = 1) : ∃ a ∈ S, ∃ b ∈ S, a + 3 ≤ b ∧ ∀ n ∈ S, n ≤ a ∨ b ≤ n := by
  obtain ⟨⟨m,start,lt⟩,leftHole,rightHole⟩ := h.2 S one
    fun n hn => ⟨by have := mem_Icc.mp (sub hn); omega,(mem_Icc.mp (sub hn)).2⟩
  let left := S.filter (fun n => n < z)
  let right := S.filter (fun n => z ≤ n)
  have hl : left.Nonempty := ⟨m, mem_filter.mpr ⟨start,lt⟩⟩
  have hr : right.Nonempty := ⟨M, mem_filter.mpr ⟨last,(Nat.le_succ _).trans h.1⟩⟩
  obtain ⟨ha, ax⟩ := mem_filter.mp (left.max'_mem hl)
  obtain ⟨hb, xb⟩ := mem_filter.mp (right.min'_mem hr)
  have nl : right.min' hr ≠ z := fun e => leftHole (e ▸ hb)
  have nr : right.min' hr ≠ z+1 := fun e => rightHole (e ▸ hb)
  refine ⟨_, ha, _, hb, by omega, ?_⟩
  intro n hn
  rcases lt_or_ge n z with hh | hh
  · exact .inl (left.le_max' n (mem_filter.mpr ⟨hn, hh⟩))
  · exact .inr (right.min'_le n (mem_filter.mpr ⟨hn, hh⟩))

theorem orderedGap {k : ℕ} (hk : 2 ≤ k) (f : Fin k → ℕ)
    (mono : StrictMono f) (init : 1 < f ⟨0, by omega⟩)
    (one : (∑ i, 1 / (f i : ℝ)) = 1)
    (h : ∃ z, Hole (f ⟨k-1, by omega⟩) z) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ f i + 3 ≤ f j := by
  let F := univ.image f
  have mem (i : Fin k) : f i ∈ F := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have sub : F ⊆ Icc 2 (f ⟨k-1, by omega⟩) := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    refine mem_Icc.mpr ⟨init.trans_le (mono.monotone (Fin.le_def.mpr (Nat.zero_le _))), ?_⟩
    exact mono.monotone (Fin.le_def.mpr (show i.val ≤ k - 1 by omega))
  have hmass : mass F = 1 := by
    unfold mass F
    rw [sum_image mono.injective.injOn]
    exact one
  obtain ⟨z,hz⟩ := h
  obtain ⟨a, ha, b, hb, jump, split⟩ := gap hz sub (mem _) hmass
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := mem_image.mp hb
  have ij : i.val < j.val := Fin.lt_def.mp (mono.lt_iff_lt.mp (by omega))
  refine ⟨i, j, ?_, jump⟩
  by_contra no
  let t : Fin k := ⟨i.val + 1, by omega⟩
  have it : i < t := Fin.lt_def.mpr (Nat.lt_succ_self _)
  have tj : t < j := Fin.lt_def.mpr (show i.val + 1 < j.val by omega)
  exact (split _ (mem t)).elim (mono it).not_ge (mono tj).not_ge

#print axioms from_pair
#print axioms binary
#print axioms mersenne_band
#print axioms first
#print axioms second
#print axioms third
#print axioms wide
#print axioms triple
#print axioms gap
#print axioms orderedGap
end Gap287.G29
