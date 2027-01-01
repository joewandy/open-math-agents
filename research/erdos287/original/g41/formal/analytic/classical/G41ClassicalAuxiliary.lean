import G41WordRules

/-! Deterministic splitting of the squarefree auxiliary product.
The chosen pair depends only on the total product and a fixed cap.
All constraints on other coprime factors are preserved exactly. -/
noncomputable section
namespace Gap287.G41.Slot
open Finset Real
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def eligible (Q : ℕ) (T : ℝ) : Finset ℕ := Q.divisors.filter (fun q : ℕ => (q:ℝ) ≤ T)
def front (Q : ℕ) (T : ℝ) := (eligible Q T).sup id
def back (Q : ℕ) (T : ℝ) := Q / front Q T
def cap (w ρ : ℝ) := exp ((0.025-ρ-0.000000001)*w)

structure Aux (Q : ℕ) (w : ℝ) : Prop where
  pos : 0 < Q
  sq : Squarefree Q
  total : log Q ≤ 0.025*w
  atom : ∀ p ∈ Q.primeFactors, log p ≤ 0.000000000001*w

variable {Q : ℕ} {w T ρ : ℝ} {a : Main.Data} {v i j : ℕ} {A : Roots.Assignment}

theorem of_root (ok : Roots.Valid a v i j A) (lo : a.v ≤ w) :
    Aux (∏ p ∈ A.image Prod.fst, p) w := by
  have pr : ∀ p ∈ A.image Prod.fst, p.Prime := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact ok.pr x hx
  have h := Word.squarefreeProduct pr
  have t := Nat.pos_of_ne_zero h.ne_zero
  refine ⟨t,h,?_,?_⟩
  · apply ((log_le_log (Nat.cast_pos.mpr t) (Word.projectedSize ok)).trans_eq (log_exp _)).trans
    linarith only [lo]
  rw [Nat.primeFactors_prod pr]
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  have e := (Rosser.blockSpec.mp (ok.mem x hx).1).2.2.2.2
  unfold Rosser.small Rosser.lg at e
  linarith only [lo,e]

theorem Aux.front_mem (h : Aux Q w) (b : 1 ≤ T) : front Q T ∈ eligible Q T := by
  have e : (eligible Q T).Nonempty :=
    ⟨1,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,h.pos.ne'⟩,by simpa using b⟩⟩
  obtain ⟨q,hq,he⟩ := exists_mem_eq_sup _ e id
  rw [front,he]
  exact hq

theorem Aux.factor (h : Aux Q w) (b : 1 ≤ T) : front Q T * back Q T = Q :=
  Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_filter.mp (h.front_mem b)).1)

theorem Aux.parts (h : Aux Q w) (b : 1 ≤ T) :
    0 < front Q T ∧ 0 < back Q T ∧ (front Q T).Coprime (back Q T) := by
  have p : 0 < front Q T * back Q T := (h.factor b).trans_gt h.pos
  exact ⟨Nat.pos_of_mul_pos_right p,Nat.pos_of_mul_pos_left p,
    Nat.coprime_of_squarefree_mul (by rw [h.factor b];exact h.sq)⟩

theorem Aux.mixed (h : Aux Q w) (b : 1 ≤ T) (S : ℕ) :
    Q.Coprime S ↔ (front Q T).Coprime S ∧ (back Q T).Coprime S := by
  rw [← Nat.coprime_mul_iff_left,h.factor b]

theorem Aux.selected (h : Aux Q w) (b : 1 ≤ T) (q d : ℕ) :
    q = front Q T ∧ q*d = Q ↔ q = front Q T ∧ d = back Q T := by
  constructor
  · rintro ⟨rfl,eq⟩
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (h.parts b).1 (eq.trans (h.factor b).symm)⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,h.factor b⟩

theorem Aux.maximal (h : Aux Q w) (b : 1 ≤ T) (ne : back Q T ≠ 1) :
    ∃ p ∈ Q.primeFactors, T < (front Q T:ℝ)*p := by
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd ne
  have pd : front Q T * p ∣ Q := (Nat.mul_dvd_mul_left (front Q T) d).trans (dvd_of_eq (h.factor b))
  have m := Nat.mem_primeFactors.mpr ⟨hp,(dvd_mul_left _ _).trans pd,h.pos.ne'⟩
  refine ⟨p,m,?_⟩
  by_contra! g
  have e : front Q T * p ∈ eligible Q T :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨pd,h.pos.ne'⟩,by exact_mod_cast g⟩
  have u : front Q T * p ≤ front Q T := le_sup (f := id) e
  have lt := Nat.mul_lt_mul_of_pos_left hp.one_lt (h.parts b).1
  rw [mul_one] at lt
  exact (not_lt_of_ge u) lt

theorem cap_one (wp : 0 < w) (hi : ρ ≤ 0.02499) : 1 ≤ cap w ρ := by
  rw [cap,one_le_exp_iff]
  exact mul_nonneg (by linarith only [hi]) wp.le

theorem Aux.split (h : Aux Q w) (wp : 0 < w) (lo : 0 ≤ ρ) (hi : ρ ≤ 0.02499) :
    log (front Q (cap w ρ)) ≤ (0.025-ρ)*w ∧
    log (back Q (cap w ρ)) ≤ (ρ+0.000000002)*w ∧
    log (front Q (cap w ρ)) + log (back Q (cap w ρ)) ≤ 0.025*w := by
  have b := cap_one wp hi
  obtain ⟨qp,dp,_⟩ := h.parts b
  have q : (0:ℝ) < front Q (cap w ρ) := Nat.cast_pos.mpr qp
  have d : (0:ℝ) < back Q (cap w ρ) := Nat.cast_pos.mpr dp
  have joint : log (front Q (cap w ρ)) + log (back Q (cap w ρ)) ≤ 0.025*w := by
    rw [← log_mul q.ne' d.ne',← Nat.cast_mul,h.factor b]
    exact h.total
  refine ⟨?_,?_,joint⟩
  · have f := (log_le_log q (mem_filter.mp (h.front_mem b)).2).trans_eq
      (log_exp ((0.025-ρ-0.000000001)*w))
    linarith only [f,wp]
  by_cases ne : back Q (cap w ρ) = 1
  · rw [ne,Nat.cast_one,log_one]
    exact mul_nonneg (by linarith only [lo]) wp.le
  obtain ⟨p,hp,v⟩ := h.maximal b ne
  have pp : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  have z := log_lt_log (show 0 < cap w ρ from exp_pos _) v
  rw [show log (cap w ρ) = _ from log_exp ((0.025-ρ-0.000000001)*w),log_mul q.ne' pp.ne'] at z
  linarith only [joint,z,h.atom p hp,wp]

#print axioms of_root
#print axioms Aux.mixed
#print axioms Aux.selected
#print axioms Aux.split
end Gap287.G41.Slot
end
