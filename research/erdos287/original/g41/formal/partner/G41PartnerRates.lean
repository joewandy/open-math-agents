import G41PartnerCost
import G41DirectReturn

/-! Prices per marked tuple with the actual signs and shortening rule.
Zero below the lower threshold gives the same lower curve there. -/
noncomputable section
namespace Gap287.G41.Partner
open Rosser Price
open scoped Classical
set_option maxHeartbeats 2800000

def direct (a : Main.Data) (v i j : ℕ) (pos : Bool) (d : ℝ) :=
  if pos then upper a v i j (min directEnd (d/2)) d
  else if 2*directEnd ≤ d then -lower a v i j directEnd d else 0

def reverse (a : Main.Data) (v i j : ℕ) := upper a v i j reverseEnd reverseLevel

variable {a : Main.Data} {v i j : ℕ} {C : Curves} {c d : ℝ}

theorem shortLevelPrice (h : Budget a v i j C c)
    (lo : 1 ≤ 17*d) (early : 17*d ≤ 2) :
    upper a v i j (d/2) d ≤ (17*canonical.U (17*d)+0.00015)*a.d^2 := by
  have dp : 0 < d := by linarith
  have q := (bounds h (by linarith : 1/34 ≤ d/2) (by linarith)
    (by linarith : 2*(d/2) ≤ d) (by linarith)).1
  have atTwo := h.law.flat (x := 2) (by norm_num) (by norm_num)
  have e := canonicalLaw.upper _ lo early
  have changeArg : d/(d/2) = 2 := by field_simp
  have pay : C.U 2 / (d/2) = 17*canonical.U (17*d) := by
    rw [div_eq_iff (by positivity : d/2 ≠ 0)]
    linarith only [e,atTwo]
  rwa [changeArg,pay] at q

theorem directPrice (h : Budget a v i j C c) (pos : Bool)
    (lo : 1 ≤ 17*d) (hi : 17*d ≤ 10) :
    direct a v i j pos d ≤ (17*canonical.f pos (17*d)+0.00015)*a.d^2 := by
  unfold direct directEnd Curves.f
  have eq : d / (4 / 68) = 17*d := by ring
  by_cases cut : 2*(4/68) ≤ d
  · obtain ⟨u,l⟩ := bounds h (by norm_num : (1:ℝ)/34 ≤ 4/68) (by norm_num)
      cut (by linarith)
    obtain ⟨f,g⟩ := Price.unique h.law.chart _ lo hi
    rw [eq,f] at u
    rw [eq,g] at l
    cases pos
    · rw [if_neg (by decide),if_pos cut,if_neg (by decide)]
      linarith only [l]
    rw [if_pos rfl,if_pos rfl,min_eq_left (by linarith : (4:ℝ)/68 ≤ d/2)]
    linarith only [u]
  · have early : 17*d ≤ 2 := by linarith
    cases pos
    · rw [if_neg (by decide),if_neg cut,if_neg (by decide),
        canonicalLaw.lower _ (by linarith) early]
      linarith only [sq_nonneg a.d]
    rw [if_pos rfl,if_pos rfl,min_eq_right (by linarith : d/2 ≤ (4:ℝ)/68)]
    exact shortLevelPrice h lo early

theorem reversePrice (h : Budget a v i j C c) :
    reverse a v i j ≤ (2/0.56986+0.00015)*a.d^2 := by
  have b := (bounds h (by norm_num [reverseEnd] : 1/34 ≤ reverseEnd)
    (by norm_num [reverseEnd]) (by norm_num [reverseLevel,reverseEnd] :
      2*reverseEnd ≤ reverseLevel) (by norm_num [reverseLevel,reverseEnd])).1
  have g := h.law.flat (x := reverseLevel/reverseEnd)
    (by norm_num [reverseLevel,reverseEnd]) (by norm_num [reverseLevel,reverseEnd])
  have val : C.U (reverseLevel/reverseEnd)/reverseEnd = 2/0.56986 := by
    unfold reverseEnd reverseLevel at *
    linarith only [g]
  rw [val] at b
  exact b

theorem chargeSize (pos : Bool)
    (lo : 1 ≤ 17*d) (hi : 17*d ≤ 10) :
    |17*canonical.f pos (17*d)+0.00015| ≤ 100 := by
  have m := lowerNonneg canonicalLaw _ lo hi
  have f := gapNonneg canonicalLaw _ lo hi
  have t : canonical.U (17*d) ≤ canonical.U 1 :=
    decreasing canonicalLaw true 1 (17*d) le_rfl lo hi
  have q := canonicalLaw.upper 1 le_rfl (by norm_num)
  cases pos <;> simp only [Curves.f,Bool.false_eq_true,if_false,if_true] <;>
    rw [abs_le] <;> constructor <;> linarith only [t,m,q,f]

#print axioms shortLevelPrice
#print axioms directPrice
#print axioms reversePrice
#print axioms chargeSize
end Gap287.G41.Partner
