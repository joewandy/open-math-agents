import G41Multiples

/-! A repeated prime either occurs twice in one draw or occurs in two
distinct draws. Summing over ordered pairs includes the diagonal. -/
noncomputable section
namespace Gap287.G41.Truncation
open Finset Real
open scoped Classical
set_option maxHeartbeats 2000000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {s t : ι → Finset ℕ} {w g : ι → ℕ → ℝ} {x : ι → ℕ}
  {R Z : ℕ}

def repeatLoss (s : ι → Finset ℕ) (w : ι → ℕ → ℝ) :=
  ∑ x ∈ Fintype.piFinset s, if Squarefree (∏ i, x i) then 0 else weight w x

/-- There is no hypothesis on how large a coordinate can be. This finite
cap is only used for the union bound, which is uniform in its value. -/
def cap (s : ι → Finset ℕ) := ∑ i, ∑ m ∈ s i, m

theorem witness (sup : Support s w R Z) (hx : x ∈ Fintype.piFinset s)
    (bad : ¬ Squarefree (∏ i, x i)) :
    ∃ n ∈ range (cap s), ∃ i j, twice (Z+n+1) i j x = 1 := by
  rw [Nat.squarefree_iff_prime_squarefree] at bad
  push Not at bad
  obtain ⟨p,pp,rep⟩ := bad
  have pd : p ∣ ∏ i, x i := (dvd_mul_right p p).trans rep
  obtain ⟨i,_,pi⟩ := ((Nat.prime_iff.mp pp).dvd_finsetProd_iff x).mp pd
  have hi := Fintype.mem_piFinset.mp hx i
  have large : Z < p := by
    by_contra! small
    have h := Nat.dvd_gcd pi (sup.wheel p pp small)
    rw [(sup.cop i _ hi).gcd_eq_one] at h
    exact pp.not_dvd_one h
  have top : p ≤ cap s := by
    have h₁ : x i ≤ ∑ m ∈ s i, m :=
      single_le_sum (f := fun n => n) (fun _ _ => Nat.zero_le _) hi
    have h₂ : (∑ m ∈ s i, m) ≤ cap s :=
      single_le_sum (f := fun j => ∑ m ∈ s j, m) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact (Nat.le_of_dvd (sup.pos _ _ hi) pi).trans (h₁.trans h₂)
  refine ⟨p-Z-1,mem_range.mpr (by omega),i,?_⟩
  rw [show Z+(p-Z-1)+1=p by omega]
  by_cases own : p*p ∣ x i
  · exact ⟨i,by simp [twice,mult,own]⟩
  have rest : p ∣ ∏ j ∈ univ.erase i, x j := by
    rw [← mul_prod_erase _ _ (mem_univ i)] at rep
    obtain ⟨m,hm⟩ := pi
    rw [hm,mul_assoc] at rep
    rcases pp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left pp.pos rep) with a|a
    · exact (own (by rw [hm]; exact mul_dvd_mul_left p a)).elim
    · exact a
  obtain ⟨j,hj,pj⟩ := ((Nat.prime_iff.mp pp).dvd_finsetProd_iff x).mp rest
  exact ⟨j,by simp [twice,mult,(mem_erase.mp hj).1.symm,pi,pj]⟩

private lemma harmonicStep (a : ℝ) (hp : 0 < a) :
    1/(a+1)^2 ≤ 1/a - 1/(a+1) := by
  field_simp
  linarith

theorem tail (z : 0 < Z) (k : ℕ) :
    (∑ n ∈ range k, 1/(((Z+n+1:ℕ):ℝ)^2)) ≤ 1/(Z:ℝ) := by
  have p : (0:ℝ) < Z := by exact_mod_cast z
  suffices e : (∑ n ∈ range k, 1/(((Z+n+1:ℕ):ℝ)^2)) ≤
      1/(Z:ℝ)-1/((Z:ℝ)+k) by
    exact e.trans (sub_le_self _ (by positivity))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,Nat.cast_succ k,← add_assoc (Z:ℝ)]
    simp only [Nat.cast_add,Nat.cast_one] at ih ⊢
    linarith only [ih,harmonicStep ((Z:ℝ)+k) (by positivity)]

def multiplicity (d : ℕ) (x : ι → ℕ) := ∑ i, ∑ j, twice d i j x

private lemma multPos (d : ℕ) (x : ι → ℕ) : 0 ≤ multiplicity d x :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => twiceNonneg _ _ _ _))

private lemma countWitness {d : ℕ} {i j : ι} (e : twice d i j x = 1) :
    1 ≤ multiplicity d x := by
  rw [← e]
  apply le_trans (single_le_sum (f := fun q => twice d i q x)
    (fun _ _ => twiceNonneg _ _ _ _) (mem_univ j))
  exact single_le_sum (f := fun r => ∑ q, twice d r q x)
    (fun _ _ => sum_nonneg (fun _ _ => twiceNonneg _ _ _ _)) (mem_univ i)

private lemma avgSum {β : Type} (s : ι → Finset ℕ) (w : ι → ℕ → ℝ)
    (J : Finset β) (f : β → (ι → ℕ) → ℝ) :
    average s w (fun x => ∑ j ∈ J, f j x) = ∑ j ∈ J, average s w (f j) := by
  simp only [average,mul_sum]
  exact sum_comm

private lemma perDivisor (nn : ∀ i, ∀ m ∈ s i, 0 ≤ w i m)
    (maj : Majorant s t w g) {d : ℕ} (hp : 0 < d) :
    average s w (multiplicity d) ≤
      (Fintype.card ι:ℝ)^2*total t g * (1/(d:ℝ)^2) := by
  unfold multiplicity
  rw [avgSum]
  apply le_trans (b := ∑ _i : ι, ∑ _j : ι, total t g * (1/(d:ℝ)^2))
  · apply sum_le_sum
    intro i _
    rw [avgSum]
    exact sum_le_sum (fun j _ => pairBound nn maj hp i j)
  · simp only [sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (by ring)

theorem repeatBound (sup : Support s w R Z) (maj : Majorant s t w g) :
    repeatLoss s w ≤ (Fintype.card ι:ℝ)^2 / Z * total t g := by
  have union : repeatLoss s w ≤ average s w
      (fun x => ∑ n ∈ range (cap s), multiplicity (Z+n+1) x) := by
    unfold repeatLoss average
    apply sum_le_sum
    intro x hx
    have p := nonneg sup.nn hx
    split
    · exact mul_nonneg p (sum_nonneg (fun _ _ => multPos _ _))
    · rename_i bad
      obtain ⟨n,hn,i,j,e⟩ := witness sup hx bad
      apply le_mul_of_one_le_right p
      apply (countWitness e).trans
      exact single_le_sum (f := fun k => multiplicity (Z+k+1) x) (fun _ _ => multPos _ _) hn
  rw [avgSum] at union
  have h := union.trans (sum_le_sum (fun _ _ => perDivisor sup.nn maj (Nat.succ_pos _)))
  rw [← mul_sum] at h
  have q := mul_le_mul_of_nonneg_left (tail sup.zp (cap s))
    (mul_nonneg (sq_nonneg (Fintype.card ι:ℝ)) (totalNonneg maj.nn))
  exact h.trans (q.trans_eq (by ring))

#print axioms witness
#print axioms tail
#print axioms repeatBound
end Gap287.G41.Truncation
