import G41Symmetry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Keeping the sum fixed, push two coordinates to their most separated
values. The two endpoint assignment sums coincide by a transposition. -/
namespace Gap287.G41.Reverse
set_option maxHeartbeats 4000000

private lemma reciprocal {A B p : ℝ} (a : 0 < A) (b : 0 < B) (h : 0 ≤ p) (k : p ≤ 1) :
    1 / (p*A+(1-p)*B) ≤ p*(1/A) + (1-p)*(1/B) := by
  have c : 0 < p*A+(1-p)*B := by
    rcases h.eq_or_lt with rfl|hp
    · simpa using b
    · exact add_pos_of_pos_of_nonneg (mul_pos hp a) (mul_nonneg (by linarith) b.le)
  refine (div_le_iff₀ c).mpr ?_
  apply le_of_mul_le_mul_right _ (mul_pos a b)
  calc
    _ ≤ 1*(A*B) + p*(1-p)*(A-B)^2 := le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg h (sub_nonneg.mpr k)) (sq_nonneg _))
    _ = _ := by field_simp; ring

private lemma chord {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) {l h p : ℝ}
    (al : 0 ≤ l) (ah : 0 ≤ h) (e : 0 ≤ p) (f : p ≤ 1) :
    weight a (p*l+(1-p)*h) * weight b (p*h+(1-p)*l) ≤
    p*(weight a l * weight b h) + (1-p)*(weight a h * weight b l) := by
  have pa : 0 < a := by omega
  have pb : 0 < b := by omega
  have c : 0 < (a+l)*(b+h) := by positivity
  have d : 0 < (a+h)*(b+l) := by positivity
  have z : 0 < p*((a+l)*(b+h))+(1-p)*((a+h)*(b+l)) := by
    rcases e.eq_or_lt with rfl|hp
    · simpa using d
    · exact add_pos_of_pos_of_nonneg (mul_pos hp c) (mul_nonneg (by linarith) d.le)
  simp only [weight,one_div_mul_one_div]
  refine le_trans (one_div_le_one_div_of_le z ?_) (reciprocal c d e f)
  calc
    _ ≤ p*((a+l)*(b+h))+(1-p)*((a+h)*(b+l)) + p*(1-p)*(h-l)^2 :=
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg e (sub_nonneg.mpr f)) (sq_nonneg _))
    _ = _ := by ring

private lemma assignChord {x : List ℕ} (g : good x) {u : List ℝ} (c : cube u)
    {l h p : ℝ} (al : 0 ≤ l) (ah : 0 ≤ h) (e : 0 ≤ p) (f : p ≤ 1) :
    assign x ((p*l+(1-p)*h)::(p*h+(1-p)*l)::u) ≤
    p*assign x (l::h::u) + (1-p)*assign x (h::l::u) := by
  rw [twoSlots,twoSlots,twoSlots,← pickMul,← pickMul,← pickAdd]
  apply pickLe
  intro a y hy
  obtain ⟨ha,gy⟩ := pickGood g hy
  rw [← pickMul,← pickMul,← pickAdd]
  apply pickLe
  intro b z hz
  have r := mul_le_mul_of_nonneg_right (chord ha (pickGood gy hz).1 al ah e f)
    (assignNonnegative z c)
  rw [add_mul,mul_assoc p,mul_assoc (1-p)] at r
  exact r

theorem spread {x : List ℕ} (g : good x) {u : List ℝ} (c : cube u)
    {s t l h : ℝ} (al : 0 ≤ l) (lo : l ≤ s) (hi : s ≤ h) (d : s+t=l+h) :
    assign x (s::t::u) ≤ assign x (l::h::u) := by
  rcases (lo.trans hi).eq_or_lt with rfl|b
  · rw [show s = l by linarith,show t = l by linarith]
  let p := (h-s)/(h-l)
  have dp : 0 < h-l := sub_pos.mpr b
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hi) dp.le
  have lp : p ≤ 1 := (div_le_iff₀ dp).mpr (by linarith)
  have hs : s = p*l+(1-p)*h := by unfold p; field_simp; ring
  have ht : t = p*h+(1-p)*l := by linarith
  have a := assignChord g c al (al.trans b.le) hp lp
  rw [← hs,← ht,assignPerm (List.Perm.swap l h u) x] at a
  exact a.trans_eq (by ring)

theorem combine {x : List ℕ} (g : good x) {u : List ℝ} (c : cube u)
    {s t : ℝ} (a : 0 ≤ s ∧ s ≤ 1) (b : 0 ≤ t ∧ t ≤ 1) :
    ∃ v w : ℝ, (0 ≤ v ∧ v ≤ 1) ∧ (w = 0 ∨ w = 1) ∧ s+t = v+w ∧
      assign x (s::t::u) ≤ assign x (v::w::u) := by
  rcases le_or_gt (s+t) 1 with e|e
  · refine ⟨s+t,0,⟨add_nonneg a.1 b.1,e⟩,.inl rfl,by ring,?_⟩
    rw [assignPerm (List.Perm.swap 0 (s+t) u) x]
    exact spread g c le_rfl a.1 (by linarith) (by ring)
  · refine ⟨s+t-1,1,⟨by linarith,by linarith⟩,.inr rfl,by ring,?_⟩
    exact spread g c (by linarith) (by linarith) a.2 (by ring)

theorem decrease {x : List ℕ} (g : good x) {u : List ℝ} (c : cube u)
    {s : ℝ} (a : 0 ≤ s) : assign x (s::u) ≤ assign x (0::u) := by
  rw [assign,assign]
  apply pickLe
  intro q y p
  have h : 0 < q := by have := (pickGood g p).1; omega
  apply mul_le_mul_of_nonneg_right _ (assignNonnegative y c)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

#print axioms spread
#print axioms combine
#print axioms decrease
end Gap287.G41.Reverse
