import Closing

/-! Verify the exported statement against the original wording. -/
open Gap287 Gap287.G24.Contact Gap287.G23 Finset

set_option exponentiation.threshold 80000
set_option maxRecDepth 180000
set_option maxHeartbeats 0

example (M : ℕ) (lo : 12196 * (1+stride) ≤ M) (hi : M ≤ 12220 * (1+stride))
    (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (mono : StrictMono s) (first : 1 < s ⟨0,by omega⟩)
    (total : ∑ i, 1 / (s i:ℝ) = 1) (last : s ⟨k-1,by omega⟩ = M) :
    3 ≤ Erdos287.max_gap k s :=
  original M lo hi k hk s mono first total last

example (M A : ℕ) (lo : 12196 * (1+stride) ≤ M) (hi : M ≤ 12220 * (1+stride))
    (first : 2 ≤ A) (total : 1 ≤ ∑ n ∈ Icc A M, 1 / (n:ℝ)) :
    LocalRange.Independent A M :=
  independent lo hi first total

example {p q r s e M : ℕ} (lo : 2^17000 ≤ M) (hi : M ≤ 2^34000)
    (ex : e = 1 ∨ e = 2) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (pr : p ≠ r) (qs : q ≠ s) (qr : q ≠ r)
    (sp : M < (7*(M.log2+1)/(10*e)+1)*p^e)
    (sq : M < (7*(M.log2+1)/(10*e)+1)*q^e)
    (sr : M < (7*(M.log2+1)/(10*e)+1)*r^e)
    (ss : M < (7*(M.log2+1)/(10*e)+1)*s^e)
    (a : Edge e M p q) (b : Edge e M q r) (c : Edge e M r s) : Jump.SafeAt M :=
  gap (chain lo hi ex hp hq hr hs pr qs qr sp sq sr ss a b c)

#print axioms Gap287.G24.Contact.reverse
#print axioms Gap287.G24.Contact.touch
#print axioms Gap287.G24.Contact.inactive
#print axioms Gap287.G24.Contact.covered
#print axioms Gap287.G24.Contact.not_both
#print axioms Gap287.G24.Contact.centre
#print axioms Gap287.G24.Contact.wide
#print axioms Gap287.G24.Contact.chain
#print axioms Gap287.G23.FinitePower.squares_spec
#print axioms Gap287.G23.FinitePower.half_factor
#print axioms Gap287.G23.FinitePower.half_power
#print axioms Gap287.G23.FinitePower.prime
#print axioms Gap287.G24.Contact.prime₁
#print axioms Gap287.G24.Contact.prime₂
#print axioms Gap287.G24.Contact.prime₃
#print axioms Gap287.G24.Contact.sizes
#print axioms Gap287.G24.Contact.fits
#print axioms Gap287.G24.Contact.inStrip
#print axioms Gap287.G24.Contact.centre_live
#print axioms Gap287.G24.Contact.prime₄
#print axioms Gap287.G24.Contact.genuine
#print axioms Gap287.G24.Contact.interval
#print axioms Gap287.G24.Contact.independent
#print axioms Gap287.G24.Contact.safe
#print axioms Gap287.G24.Contact.gap
#print axioms Gap287.G24.Contact.original
