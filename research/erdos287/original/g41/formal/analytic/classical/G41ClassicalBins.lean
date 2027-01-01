import G41ClassicalGate

/-! The only bins used below are decided independently on each
coordinate. Every labelled subproduct stays in its prescribed interval
when coordinates are exchanged within these bins. -/
noncomputable section
namespace Gap287.G41.Slot
open Real Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

def bin (n : ℕ) : ℕ := ⌊log n * 10^23⌋₊
def base (j : ℕ) : ℕ := ⌈exp ((j:ℝ)/10^23)⌉₊

structure Near (q p : ℕ) : Prop where
  pos : 0 < q
  le : q ≤ p
  upper : log p ≤ log q + 1/10^23

theorem base_pos (j : ℕ) : 0 < base j := Nat.ceil_pos.mpr (exp_pos _)

theorem bin_near {n : ℕ} (np : 0 < n) : Near (base (bin n)) n := by
  have p : (0:ℝ) < n := Nat.cast_pos.mpr np
  have h : 0 ≤ log n := log_nonneg (by exact_mod_cast np)
  have e : (bin n:ℝ) ≤ log n * 10^23 := Nat.floor_le (by positivity)
  have u : log n * 10^23 < (bin n:ℝ)+1 := Nat.lt_floor_add_one _
  have e' : (bin n:ℝ)/10^23 ≤ log (base (bin n)) :=
    (le_log_iff_exp_le (Nat.cast_pos.mpr (base_pos _))).mpr (Nat.le_ceil _)
  refine ⟨base_pos _,Nat.ceil_le.mpr ?_,by linarith only [e',u]⟩
  exact (le_log_iff_exp_le p).mp ((div_le_iff₀ (by norm_num)).mpr e)

theorem bin_bound {n : ℕ} {x : ℝ} (p : 0 < n) (b : (n:ℝ) ≤ x) :
    bin n ≤ ⌊log x * 10^23⌋₊ :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right (log_le_log (Nat.cast_pos.mpr p) b)
    (by norm_num))

variable {ι : Type} {q p : ι → ℕ}

def value (p : ι → ℕ) (xs : List ι) := (xs.map p).prod
def nominal (p : ι → ℕ) (i : ι) := base (bin (p i))
def Within (q p : ι → ℕ) := ∀ i, Near (q i) (p i)

theorem nominal_ok (hp : ∀ i, 0 < p i) : Within (nominal p) p :=
  fun i => bin_near (hp i)

theorem value_pos (hp : ∀ i, 0 < p i) (xs : List ι) : 0 < value p xs :=
  Nat.cast_pos (α:=ℝ) |>.mp (mass_prod p hp xs).1

theorem value_log (hp : ∀ i, 0 < p i) (xs : List ι) :
    log (value p xs) = mass p xs := (mass_prod p hp xs).2

theorem value_cons (p : ι → ℕ) (i : ι) (xs : List ι) :
    value p (i::xs) = p i * value p xs := rfl

theorem Within.lower (h : Within q p) : ∀ i, 0 < q i := fun i => (h i).pos
theorem Within.upper (h : Within q p) : ∀ i, 0 < p i := fun i => (h i).pos.trans_le (h i).le

theorem value_le (h : ∀ i, q i ≤ p i) (xs : List ι) : value q xs ≤ value p xs := by
  induction xs with
  | nil => exact le_rfl
  | cons i xs ih => exact Nat.mul_le_mul (h i) ih

theorem Within.mass_le (h : Within q p) (xs : List ι) :
    mass q xs ≤ mass p xs := by
  rw [← value_log h.lower,← value_log h.upper]
  exact log_le_log (Nat.cast_pos.mpr (value_pos h.lower _))
    (Nat.cast_le.mpr (value_le (fun i => (h i).le) _))

theorem Within.mass_upper (h : Within q p) (xs : List ι) :
    mass p xs ≤ mass q xs + xs.length/10^23 := by
  induction xs with
  | nil => simp [mass]
  | cons i xs ih =>
    rw [mass_cons,mass_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    unfold Rosser.lg
    linarith only [ih,(h i).upper]

theorem Within.band (h : Within q p) {xs : List ι} (n : xs.length ≤ 10^18+3) :
    value p xs ∈ Ico (value q xs) (2 * value q xs) := by
  refine mem_Ico.mpr ⟨value_le (fun i => (h i).le) xs,?_⟩
  have vp : (0:ℝ) < value p xs := Nat.cast_pos.mpr (value_pos h.upper _)
  have vq : (0:ℝ) < value q xs := Nat.cast_pos.mpr (value_pos h.lower _)
  have z : (xs.length:ℝ) ≤ 10^18+3 := by exact_mod_cast n
  have lim : log (value p xs) < log (2*(value q xs:ℝ)) := by
    rw [log_mul (by norm_num) vq.ne',value_log h.lower,value_log h.upper]
    linarith only [h.mass_upper xs,z,log_two_gt_d9]
  exact_mod_cast (log_lt_log_iff vp (by positivity)).mp lim

#print axioms bin_near
#print axioms Within.mass_upper
#print axioms Within.band
end Gap287.G41.Slot
end
