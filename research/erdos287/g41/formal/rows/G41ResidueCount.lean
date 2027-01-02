import G41Coordinates

/-! Counting the chosen progression against its continuous length.
A half-open interval costs strictly less than one argument. -/
noncomputable section
namespace Gap287.G41.Setup
open Finset Real Length
set_option maxHeartbeats 1300000

variable {w r : ℕ} {l t : ℝ}

theorem exactCount (rw : r < w) (hl : (r:ℝ) ≤ l) (lt : l ≤ t) (s : Finset ℕ)
    (spec : ∀ n, n ∈ s ↔ n % w = r ∧ l < (n:ℝ) ∧ (n:ℝ) ≤ t) :
    |(s.card:ℝ) - (t-l)/w| < 1 := by
  have wp : 0 < w := by omega
  have wp' : (0:ℝ) < w := by exact_mod_cast wp
  let L := (l-r)/w
  let T := (t-r)/w
  have a : 0 ≤ L := div_nonneg (sub_nonneg.mpr hl) wp'.le
  have c : L ≤ T := div_le_div_of_nonneg_right (sub_le_sub_right lt _) wp'.le
  have d : ⌊L⌋₊ ≤ ⌊T⌋₊ := Nat.floor_mono c
  have step (n : ℕ) : n ∈ Ioc ⌊L⌋₊ ⌊T⌋₊ ↔
      l < ((r+w*n:ℕ):ℝ) ∧ ((r+w*n:ℕ):ℝ) ≤ t := by
    rw [mem_Ioc,Nat.floor_lt a,Nat.le_floor_iff (a.trans c),Nat.cast_add,Nat.cast_mul]
    unfold L T
    rw [div_lt_iff₀ wp',le_div_iff₀ wp']
    constructor <;> rintro ⟨x,y⟩ <;> constructor <;> linarith only [x,y]
  have size : (Ioc ⌊L⌋₊ ⌊T⌋₊).card = s.card := by
    apply card_bij (fun n _ => r+w*n)
    · intro n hn
      exact (spec _).mpr ⟨by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt rw],(step n).mp hn⟩
    · exact fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left wp (Nat.add_left_cancel eq)
    intro n hn
    obtain ⟨res,lo,hi⟩ := (spec n).mp hn
    have eq := Nat.mod_add_div n w
    rw [res] at eq
    exact ⟨n/w,(step _).mpr (by rw [eq]; exact ⟨lo,hi⟩),eq⟩
  have delta : (t-l)/w = T-L := by unfold T L; rw [← sub_div];ring
  rw [← size,Nat.card_Ioc,Nat.cast_sub d,delta,abs_lt]
  constructor <;> linarith only [Nat.floor_le a,Nat.floor_le (a.trans c),
    Nat.lt_floor_add_one L,Nat.lt_floor_add_one T]

variable (b : Forms) {M : ℕ} (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

theorem absorbsF :
    (2:ℝ)^((b.k:ℝ)^(1.6:ℝ)) < V b M ^ (0.005:ℝ) := by
  have kp : (1:ℝ) ≤ b.k := by exact_mod_cast (show 1 ≤ b.k by have := b.kLower;omega)
  have q : (b.k:ℝ)^(1.6:ℝ) ≤ (b.k:ℝ)^2 := by
    rw [← rpow_two]
    exact rpow_le_rpow_of_exponent_le kp (by norm_num)
  have v := logPower b big
  rw [← log_lt_log_iff (by positivity) (rpow_pos_of_pos v _),
      log_rpow (by norm_num),log_rpow v]
  linarith only [workingLog b big,q,sq_nonneg (b.k:ℝ),
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (show 0 ≤ (b.k:ℝ)^(1.6:ℝ) by positivity),
    show 0 ≤ (b.k:ℝ)^(1.6:ℝ) by positivity]

theorem smallPowerV : V b M ^ (0.005:ℝ) < V b M / 2 := by
  have v := logPower b big
  have kp : (2:ℝ) ≤ b.k := by exact_mod_cast b.kLower
  rw [← log_lt_log_iff (rpow_pos_of_pos v _) (by positivity),log_rpow v,
    log_div v.ne' (by norm_num)]
  nlinarith only [kp,workingLog b big,log_two_lt_d9]

theorem wheelRoom (wp : 0 < b.W)
    (budget : log (b.W:ℝ) < (2:ℝ)^((b.k:ℝ)^(1.6:ℝ))) :
    10^10*(b.W:ℝ) < X b M := by
  have l := half b big
  have wx : (0:ℝ) < b.W := Nat.cast_pos.mpr wp
  have xp := endpoint b (show 0 < M by have := Forms.large big;omega)
  have cost := budget.trans ((absorbsF b big).trans (smallPowerV b big))
  rw [← log_lt_log_iff (by positivity) xp,log_mul (by norm_num) wx.ne',log_pow]
  change _ < V b M
  push_cast
  linarith only [l,b.logLarge big,cost,log_le_self (by norm_num : (0:ℝ) ≤ 10)]

theorem sampleCount (proper : b.r < b.W)
    (budget : log (b.W:ℝ) < (2:ℝ)^((b.k:ℝ)^(1.6:ℝ))) :
    |((b.sample M).card:ℝ) - Length.mass b M| < 1 ∧ 10^7 < Length.mass b M ∧ (b.sample M).Nonempty := by
  have wp : 0 < b.W := by omega
  have r : (b.r:ℝ) < b.W := by exact_mod_cast proper
  have w : (0:ℝ) < b.W := by exact_mod_cast wp
  have room := wheelRoom b big wp budget
  have u := exactCount (l := 2.997*X b M) (t := 2.999*X b M) proper
    (by linarith only [room,r,w]) (by linarith only [room,w])
    (b.sample M) (fun _ => progression b)
  have m : 10^7 < Length.mass b M := by
    rw [Length.mass,lt_div_iff₀ w]
    linarith only [room,w]
  rw [show 2.999*X b M - 2.997*X b M = 0.002*X b M by ring] at u
  change |((b.sample M).card:ℝ) - Length.mass b M| < 1 at u
  refine ⟨u,m,card_pos.mp ?_⟩
  have h : (0:ℝ) < (b.sample M).card := by linarith only [m,(abs_lt.mp u).1]
  exact_mod_cast h

#print axioms exactCount
#print axioms absorbsF
#print axioms smallPowerV
#print axioms wheelRoom
#print axioms sampleCount
end Gap287.G41.Setup
