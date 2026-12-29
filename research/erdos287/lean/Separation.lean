import Rigidity

/-!
A small linear relation between two bases raised to the same exponent
is impossible under two short residue certificates. Zero and both signs
of the unknown difference of cofactor masses are included.
-/
namespace Gap287.G24.Contact

variable {P C X Y a b u v H B x y i j : ℤ} {e : ℕ}

theorem power (dv : P ∣ a*(x*a-C)) (e : ℕ) :
    P ∣ a*((x*a)^e-C^e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show a*((x*a)^(e+1)-C^(e+1)) =
        a*((x*a)^e-C^e)*(x*a) + a*(x*a-C)*C^e by rw [pow_succ, pow_succ]; ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_left dv _)

theorem relate (pa : P ∣ a*(x*a-C)) (qb : P ∣ b*(y*b-C)) (e : ℕ) :
    P ∣ (a*b)^(e+1)*(x^e*i-y^e*j)-C^e*(a*b*(b^e*i-a^e*j)) := by
  rw [show (a*b)^(e+1)*(x^e*i-y^e*j)-C^e*(a*b*(b^e*i-a^e*j)) =
      a*((x*a)^e-C^e)*(b^(e+1)*i)-b*((y*b)^e-C^e)*(a^(e+1)*j) by
        simp only [pow_succ, mul_pow]; ring]
  exact dvd_sub (dvd_mul_of_dvd_left (power pa e) _) (dvd_mul_of_dvd_left (power qb e) _)

def Half (P C H B : ℤ) (e : ℕ) : Prop :=
  ∃ u v : ℤ, 0 < u ∧ 0 ≤ v ∧ P ∣ u*C + v ∧
    u*(H^(2*e+2)*B)+v*(H^(e+2)*B) < P

def Both (P C H B : ℤ) (e : ℕ) : Prop :=
  Half P (C^e) H B e ∧ Half P (-(C^e)) H B e

theorem positive (h : Half P C H B e) (div : P ∣ X-C*Y)
    (hx : 0 < X) (mx : X ≤ H^(2*e+2)*B)
    (hy : 0 ≤ Y) (my : Y ≤ H^(e+2)*B) : False := by
  obtain ⟨u,v,up,vp,dv,lt⟩ := h
  have pos : 0 < u*X+v*Y := by positivity
  have ds : P ∣ u*X+v*Y := by
    rw [show u*X+v*Y = (X-C*Y)*u+(u*C+v)*Y by ring]
    exact dvd_add (dvd_mul_of_dvd_left div _) (dvd_mul_of_dvd_left dv _)
  have sm : |u*X+v*Y| < P := by
    rw [abs_of_pos pos]
    exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left mx up.le)
      (mul_le_mul_of_nonneg_left my vp)) lt
  exact pos.ne' (Rigidity.smallZero ds sm)

theorem separate (h : Both P C H B e) (pa : P ∣ a*(x*a-C)) (qb : P ∣ b*(y*b-C))
    (ap : 0 < a) (bp : 0 < b) (ah : a ≤ H) (bh : b ≤ H)
    (ii : 0 ≤ i) (jj : 0 ≤ j) (iu : i ≤ B) (ju : j ≤ B)
    (lo : 0 < x^e*i-y^e*j) (hi : x^e*i-y^e*j ≤ B) : False := by
  have hp := ap.trans_le ah
  have bn := ii.trans iu
  have ax : a*b ≤ H*H := by gcongr
  have mx : (a*b)^(e+1)*(x^e*i-y^e*j) ≤ H^(2*e+2)*B := by
    calc
      _ ≤ (H*H)^(e+1)*B := by gcongr
      _ = _ := by rw [← sq, ← pow_mul, mul_add, mul_one]
  have right : a*b*(b^e*i) ≤ H^(e+2)*B := by
    calc
      _ ≤ H*H*(H^e*B) := by gcongr
      _ = _ := by rw [pow_add]; ring
  have left : a*b*(a^e*j) ≤ H^(e+2)*B := by
    calc
      _ ≤ H*H*(H^e*B) := by gcongr
      _ = _ := by rw [pow_add]; ring
  have hx : 0 < (a*b)^(e+1)*(x^e*i-y^e*j) := by positivity
  have ds := relate (i := i) (j := j) pa qb e
  rcases le_total 0 (a*b*(b^e*i-a^e*j)) with pos | neg
  · apply positive h.1 ds hx mx pos
    rw [mul_sub]
    exact (sub_le_self _ (by positivity)).trans right
  · apply positive h.2 (Y := -(a*b*(b^e*i-a^e*j))) (by rw [neg_mul_neg]; exact ds)
      hx mx (neg_nonneg.mpr neg)
    rw [mul_sub,neg_sub]
    exact (sub_le_self _ (by positivity)).trans left

#print axioms power
#print axioms relate
#print axioms positive
#print axioms separate
end Gap287.G24.Contact
