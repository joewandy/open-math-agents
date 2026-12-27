import RenewCap

/-!
A forbidden site is absent from every unit reciprocal sum bounded by M.
The original row_dvd works for any common multiple of the cofactors.
-/

section
namespace Gap287.G23.RenewRow

open Finset
set_option exponentiation.threshold 10000

variable {M K D p g z : ℕ}

def Omitted (M z : ℕ) : Prop :=
  ∀ S : Finset ℕ, mass S = 1 → (∀ n ∈ S, 0 < n ∧ n ≤ M) → z ∉ S

theorem Omitted.down {m : ℕ} (h : Omitted M z) (le : m ≤ M) :
    Omitted m z := by
  intro S unit bounds
  exact h S unit (fun n hn => ⟨(bounds n hn).1, (bounds n hn).2.trans le⟩)

theorem omitted_pow (c : Cap K D) (hp : p.Prime) (hg : 0 < g)
    (small : K*D < p) (upper : M < (K+1)*p^g) (div : p^g ∣ z) :
    Omitted M z := by
  intro S unit bounds hit
  let d := p^g
  let A := S.filter (fun n => d ∣ n)
  have dp : 0 < d := pow_pos hp.pos _
  have cof (n : ℕ) (hn : n ∈ A) : n / d ∈ Icc 1 K := by
    obtain ⟨hnS,dv⟩ := mem_filter.mp hn
    obtain ⟨pos,le⟩ := bounds n hnS
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le dp).mpr (by
      rw [one_mul]; exact Nat.le_of_dvd pos dv),
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul dp).mpr (le.trans_lt upper))⟩
  have clear (n : ℕ) (hn : n ∈ A) : n / d ∣ D :=
    c.clears _ (mem_Icc.mp (cof n hn)).1 (mem_Icc.mp (cof n hn)).2
  have inj : Set.InjOn (fun n => n/d) ↑A := by
    intro i hi j hj eq
    change i/d = j/d at eq
    rw [← Nat.div_mul_cancel (show d ∣ i from (mem_filter.mp hi).2),
        ← Nat.div_mul_cancel (show d ∣ j from (mem_filter.mp hj).2), eq]
  have count : #A ≤ K := by
    simpa using card_le_card_of_injOn (fun n => n/d) (fun n => cof n) inj
  let T := ∑ n ∈ A, D / (n / d)
  have bound : T < p := calc
    T ≤ #A * D := by
      simpa using sum_le_card_nsmul A (fun n => D / (n/d)) D (fun _ _ => Nat.div_le_self ..)
    _ ≤ K * D := Nat.mul_le_mul_right _ count
    _ < p := small
  have dvd : p ∣ T := row_dvd unit (fun n hn => (bounds n hn).1) hp hg
    (fun n hn hd => clear n (mem_filter.mpr ⟨hn,hd⟩))
  have hz : z ∈ A := mem_filter.mpr ⟨hit, div⟩
  have pos : 0 < D / (z/d) :=
    Nat.div_pos (Nat.le_of_dvd c.pos (clear z hz)) (mem_Icc.mp (cof z hz)).1
  have good : 0 < T := pos.trans_le
    (single_le_sum (f := fun n => D / (n/d)) (fun _ _ => Nat.zero_le _) hz)
  exact bound.not_ge (Nat.le_of_dvd good dvd)

theorem omitted (hp : p.Prime) (hg : 0 < g) (big : 2^6710 < p)
    (upper : M < 4601*p^g) (div : p^g ∣ z) : Omitted M z :=
  omitted_pow cap hp hg (threshold.trans big) upper div

theorem omitted_pair {x y : ℕ} (hx : Omitted M x) (hy : Omitted M y)
    (pair : (x = z ∧ y = z+1) ∨ (x = z+1 ∧ y = z)) :
    Omitted M z ∧ Omitted M (z+1) := by
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hx,hy⟩
  · exact ⟨hy,hx⟩

#print axioms Omitted.down
#print axioms omitted_pow
#print axioms omitted
#print axioms omitted_pair
end Gap287.G23.RenewRow
end
