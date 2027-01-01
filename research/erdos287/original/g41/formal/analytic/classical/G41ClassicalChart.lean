import G41ClassicalIntervals

/-! Transfer the checked Fits witness to absolute logarithms of the
nominal sizes, including the two actual auxiliary coordinates. -/
noncomputable section
namespace Gap287.G41.Slot
open Real
open scoped Classical
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

structure Chart (w B X a b ε : ℝ) : Prop where
  positive : 0 < w
  low : 0.47499999995*w ≤ X
  split : 0.000001*w ≤ B-X
  high : B ≤ 0.57452*w
  order : b ≤ a
  short : 0 ≤ b
  inside : 2*B-(a+b) ≤ 0.89982*w
  outside : 2*B+3*(a+b) ≤ 1.89982*w
  sum : a+b ≤ 0.342*w
  rem : 0 ≤ ε ∧ ε ≤ 0.025*w

variable {m l : ℕ} {q : Pos m l → ℕ} {D : Deal m l}
  {w n z ρ s₀ r₀ d₀ s r a b σ ε : ℝ} {L : List ℝ}

theorem absolute (wp : 0 < w)
    (t : Cells.Fits L (n/w-0.025-0.000002) z ρ s₀ r₀ d₀)
    (hz : 0.45 ≤ z ∧ z ≤ 0.57158)
    (hq : σ ≤ (0.025-ρ)*w) (he : ε ≤ (ρ+0.000000002)*w)
    (ee : 0 ≤ ε ∧ ε ≤ 0.025*w)
    (hs : s ≤ s₀*w) (hr : r ≤ (r₀+0.000004)*w)
    (hd : a+b ≤ d₀*w) (hf : 2*r-(a+b) ≤ (2*r₀-d₀+0.000008)*w)
    (ho : b ≤ a) (hp : 0 ≤ b) (hl : 0.49999999995*w ≤ s+r+σ+ε) :
    Chart w (n+r+ε-0.025*w) (s+r+σ+ε-0.025*w) a b ε := by
  have hq' := (div_le_iff₀ wp).mpr hq
  have he' := (div_le_iff₀ wp).mpr he
  have hs' := (div_le_iff₀ wp).mpr hs
  have hr' := (div_le_iff₀ wp).mpr hr
  have hd' := (div_le_iff₀ wp).mpr hd
  have hf' := (div_le_iff₀ wp).mpr hf
  have hl' := (le_div_iff₀ wp).mpr hl
  rw [sub_div,mul_div_assoc] at hf'
  rw [add_div,add_div,add_div] at hl'
  obtain ⟨low,gap,high,total,ins,out⟩ := Cells.traceFromFit t hz (s/w) (r/w) (σ/w)
    (ε/w) ((a+b)/w) hq' he' (by linarith only [hs']) (by linarith only [hr'])
      (by linarith only [hd']) (by linarith only [hf']) hl'
  have j : (n+r+ε-0.025*w)/w = n/w+r/w+ε/w-0.025 := by
    rw [sub_div,add_div,add_div,mul_div_cancel_right₀ _ wp.ne']
  have k : (s+r+σ+ε-0.025*w)/w = s/w+r/w+σ/w+ε/w-0.025 := by
    rw [sub_div,add_div,add_div,add_div,mul_div_cancel_right₀ _ wp.ne']
  refine ⟨wp,?_,?_,?_,ho,hp,?_,?_,(div_le_iff₀ wp).mp total,ee⟩
  · exact (le_div_iff₀ wp).mp (by rw [k];exact low)
  · exact (le_div_iff₀ wp).mp (by rw [sub_div,j,k];exact gap)
  · exact (div_le_iff₀ wp).mp (by rw [j];exact high)
  · exact (div_le_iff₀ wp).mp (by rw [sub_div,mul_div_assoc,j];exact ins)
  exact (div_le_iff₀ wp).mp (by rw [add_div,mul_div_assoc,j,mul_div_assoc];exact out)

def Deal.B (D : Deal m l) (w n : ℝ) (q : Pos m l → ℕ) :=
  n + log (D.R q) - 0.025*w

def Deal.X (D : Deal m l) (w : ℝ) (q : Pos m l → ℕ) :=
  log (D.S q) + log (D.R q) - 0.025*w

theorem Deal.Placed.chart (h : D.Placed w (n/w) ρ q) (t : Shifted w ρ q) :
    Chart w (D.B w n q) (D.X w q) (log (D.A₁ q)) (log (D.A₂ q)) (log (q .extra)) := by
  obtain ⟨_,_,s₀,r₀,d₀,hz,fit,hs,hr,hd,hf⟩ := h
  have sc : log (D.S q) = log (q .shared) + mass q D.common := by
    rw [Deal.S,value_log t.pos,Deal.shared,mass_cons]
    rfl
  have rc : log (D.R q) = (log (q .short) + mass q D.other) + log (q .extra) := by
    rw [Deal.R,value_log t.pos,Deal.rest,mass_cons,mass_cons]
    exact add_comm _ _
  have lens : log (D.S q) + log (D.R q) =
      mass q D.common + (log (q .short) + mass q D.other) +
        log (q .shared) + log (q .extra) := by
    rw [sc,rc]
    ring
  have hl := t.total
  rw [← D.total,pair_log (a:=D.S q) (b:=D.R q) (value_pos t.pos _) (value_pos t.pos _),lens] at hl
  have ord : log (D.A₂ q) ≤ log (D.A₁ q) := log_le_log
    (Nat.cast_pos.mpr (value_pos t.pos _)) (Nat.cast_le.mpr (D.order t.pos))
  have la : log (D.A₁ q) = mass q D.left := value_log t.pos _
  have lb : log (D.A₂ q) = mass q D.right := value_log t.pos _
  have hε := t.aux
  rw [aux_log t.pos] at hε
  rw [Deal.B,Deal.X,lens,rc,← add_assoc]
  have he : log (q .extra) ≤ 0.025*w := by linarith only [hε,log_natCast_nonneg (q .shared)]
  refine absolute t.wp fit hz t.shared t.extra ⟨log_natCast_nonneg _,he⟩ hs
    ?_ ?_ ?_ ord (log_natCast_nonneg _) hl
  · linarith only [hr,t.short]
  · rwa [la,lb]
  rw [la,lb]
  linarith only [hf,t.short]

theorem Shifted.joint (h : Shifted w ρ q) :
    log (q .shared) + log (q .extra) ≤ 0.025*w :=
  (aux_log h.pos).symm.le.trans h.aux

#print axioms absolute
#print axioms Deal.Placed.chart
#print axioms Shifted.joint
end Gap287.G41.Slot
end
