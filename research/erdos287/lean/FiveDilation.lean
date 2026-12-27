import FivePlace

/-! A count of allowed dilations, including all four coprimality costs. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

namespace Level

def band (a b : ℝ) := Ioc ⌊a⌋₊ ⌊b⌋₊

variable {a b : ℝ} {n q : ℕ}

theorem mem_band (lo : 0 ≤ a) (le : a ≤ b) : n ∈ band a b ↔ a < n ∧ (n:ℝ) ≤ b := by
  rw [band,mem_Ioc,Nat.floor_lt lo,Nat.le_floor_iff (lo.trans le)]

theorem band_size (lo : 0 ≤ a) (le : a ≤ b) :
    b-a-1 < #(band a b) ∧ (#(band a b):ℝ) ≤ b-a+1 := by
  rw [band,Nat.card_Ioc,Nat.cast_sub (Nat.floor_mono le)]
  constructor
  · linarith only [Nat.lt_floor_add_one b,Nat.floor_le lo]
  · linarith only [Nat.lt_floor_add_one a,Nat.floor_le (lo.trans le)]

def divisible (T : Finset ℕ) (q : ℕ) := T.filter (fun n => q ∣ n)

theorem quotient_count {T : Finset ℕ} (pos : 0 < q) (lo : 0 ≤ a) (le : a ≤ b)
    (range : ∀ n ∈ T, a < n ∧ (n:ℝ) ≤ b) :
    #(divisible T q) ≤ #(band (a/q) (b/q)) := by
  have qp : (0:ℝ) < q := Nat.cast_pos.mpr pos
  have recover : ∀ n ∈ divisible T q, n/q*q = n :=
    fun n hn => Nat.div_mul_cancel (mem_filter.mp hn).2
  apply card_le_card_of_injOn (fun n => n/q)
  · intro n hn
    rw [Finset.mem_coe,mem_band (div_nonneg lo qp.le) (div_le_div_of_nonneg_right le qp.le),
      div_lt_iff₀ qp,le_div_iff₀ qp,← Nat.cast_mul,recover n hn]
    exact range n (mem_filter.mp hn).1
  · intro n hn m hm eq
    exact (recover n hn).symm.trans ((congrArg (fun j => j*q) eq).trans (recover m hm))

theorem cost (pos : 0 < q) (lo : 0 ≤ a) (le : a ≤ b) :
    (#(divisible (band a b) q):ℝ) ≤ (b-a)/q+1 := by
  have qp : (0:ℝ) < q := Nat.cast_pos.mpr pos
  have bound := quotient_count (T := band a b) pos lo le (fun _ hn => (mem_band lo le).mp hn)
  rw [sub_div]
  exact (Nat.cast_le.mpr bound).trans
    (band_size (div_nonneg lo qp.le) (div_le_div_of_nonneg_right le qp.le)).2

variable (g : Level)

def allowed :=
  let W := band (0.95*g.X) g.X
  W \ (((divisible W 3 ∪ divisible W 5) ∪ divisible W 11) ∪ divisible W g.p)

theorem X_big : 1000 ≤ g.X := by
  apply (le_div_iff₀ (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 10^9) g.up)
    g.lp) g.xp)).mpr
  rw [show 1000*(10^9*g.u*g.L*g.x) = g.A by rw [g.threshold]; ring]
  exact g.long

theorem eligible (l : ℕ) (hl : l ∈ g.allowed) : g.Dilation l := by
  dsimp only [allowed,divisible] at hl
  simp only [mem_sdiff,mem_union,mem_filter] at hl
  obtain ⟨inW,no⟩ := hl
  have range := (mem_band (by linarith [g.X_pos] : 0 ≤ 0.95*g.X)
    (by linarith [g.X_pos] : 0.95*g.X ≤ g.X)).mp inW
  have cc (q : ℕ) (prime : q.Prime) (bad : ¬ (l ∈ band (0.95*g.X) g.X ∧ q ∣ l)) :
      l.Coprime q := (prime.coprime_iff_not_dvd.mpr (fun dv => bad ⟨inW,dv⟩)).symm
  have a := cc 3 (by decide) (fun h => no (.inl (.inl (.inl h))))
  have b := cc 5 (by decide) (fun h => no (.inl (.inl (.inr h))))
  have c := cc 11 (by decide) (fun h => no (.inl (.inr h)))
  have d := cc g.p g.prime (fun h => no (.inr h))
  exact ⟨range.1,range.2,((a.mul_right b).mul_right c).mul_right d⟩

theorem allowed_count : 0.012*g.X < #(g.allowed) := by
  let W := band (0.95*g.X) g.X
  let U := divisible W 3 ∪ divisible W 5
  let V := U ∪ divisible W 11
  let B := V ∪ divisible W g.p
  have hn : 0 ≤ 0.95*g.X := by linarith [g.X_pos]
  have he : 0.95*g.X ≤ g.X := by linarith [g.X_pos]
  have costs (q : ℕ) (hp : 0 < q) : (#(divisible W q):ℝ) ≤ (g.X-0.95*g.X)/q+1 :=
    cost hp hn he
  have np : (165:ℝ) < g.p := by exact_mod_cast g.p_big
  have cp : (g.X-0.95*g.X)/(g.p:ℝ) ≤ (g.X-0.95*g.X)/165 :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr he) (by norm_num) np.le
  have sum : (#W:ℝ) ≤ #(g.allowed) + (#(divisible W 3):ℝ) + #(divisible W 5)
      + #(divisible W 11) + #(divisible W g.p) := by
    have c1 : #U ≤ #(divisible W 3) + #(divisible W 5) := card_union_le _ _
    have c2 : #V ≤ #U + #(divisible W 11) := card_union_le _ _
    have c3 : #B ≤ #V + #(divisible W g.p) := card_union_le _ _
    have c4 : #W ≤ #(g.allowed) + #B := by
      change #W ≤ #(W \ B) + #B
      rw [card_sdiff]
      have := card_le_card (inter_subset_left (s₁ := B) (s₂ := W))
      omega
    exact_mod_cast (show #W ≤ #(g.allowed) + #(divisible W 3) + #(divisible W 5)
      + #(divisible W 11) + #(divisible W g.p) by omega)
  have size : g.X-0.95*g.X-1 < #W := (band_size hn he).1
  have c3 := costs 3 (by decide)
  have c5 := costs 5 (by decide)
  have c11 := costs 11 (by decide)
  norm_num only [Nat.cast_ofNat] at c3 c5 c11
  linarith only [size,sum,c3,c5,c11,costs g.p g.prime.pos,cp,g.X_big]

theorem exists_dilation : ∃ l, g.Dilation l := by
  obtain ⟨l,hl⟩ := card_pos.mp (Nat.cast_pos.mp ((mul_pos (by norm_num) g.X_pos).trans g.allowed_count))
  exact ⟨l,g.eligible l hl⟩

end Level

end Gap287.G23.Five
end
