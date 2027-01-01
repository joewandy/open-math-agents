import G41HBBlendBatch
import G41ClassicalCertificate

/-! The batch bounds for the actual kernels. The two short lengths come
from the divisor count on the retained complete modulus. The late length
comes from the signed packing certificate for the actual ordered word. -/
noncomputable section
namespace Gap287.G41.HB.Blend
open Finset Real Rosser
open scoped Classical
set_option maxHeartbeats 3300000

variable {a : Main.Data} {v i j f n h m l : ℕ} {x b z : ℝ}
    {E : Roots.Assignment} {F : Finset Roots.Assignment} {c : Roots.Assignment → ℝ}
    {s t r y : List ℕ} {row : Cells.Row} {early u adapt neg : Bool}

theorem length_price {v : ℝ} (e : ((2:ℝ)^n) ≤ exp (v^(0.03:ℝ))) :
    n < lengths v := by
  have l := log_le_log (by positivity) e
  rw [log_pow,log_exp] at l
  have c := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) n)
  apply Nat.lt_succ_of_le
  apply (Nat.cast_le (α:=ℝ)).mp
  exact (show (n:ℝ) ≤ 2*v^(0.03:ℝ) by linarith only [l,c,Nat.cast_nonneg (α:=ℝ) n]).trans
    (Nat.le_ceil _)

theorem cheap_lengths (fp : 0 < f) (ch : Slot.cheap x f n h m l) :
    n < lengths (log x) ∧ h < lengths (log x) := by
  have a : 0 < f.divisors.card := card_pos.mpr
    ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,fp.ne'⟩⟩
  have p : 0 < Slot.count f n h m l := by unfold Slot.count; positivity
  have both : 2^n*2^h ∣ Slot.count f n h m l :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have tag (r : ℕ) (d : 2^r ∣ 2^n*2^h) : r < lengths (log x) := by
    have b : (2:ℝ)^r ≤ (Slot.count f n h m l:ℝ) := by
      exact_mod_cast Nat.le_of_dvd p (d.trans both)
    exact length_price (b.trans (le_of_lt ch))
  exact ⟨tag n (dvd_mul_right _ _),tag h (dvd_mul_left _ _)⟩

theorem cheap_actual {q : Term.Request}
    (g : Setup.Genuine a.b v) (hi : i ∈ a.test.labels) (ok : Roots.Valid a v i j E)
    (nd : t.Nodup) (allow : Term.Allowed a v q t.toFinset)
    (word : (s,r) ∈ Term.words a v q E)
    (main : CRT.modulus a.b i E (Term.primes (s,r) t.toFinset) ∈ Large.mainRange x) :
    Slot.cheap x (Setup.F a.b i) E.card s.length t.length r.length := by
  have amount := (Slot.measure g hi ok nd allow word).2
  have h₀ := (mem_filter.mp main).2
  unfold Large.exceptional at h₀
  rw [amount,not_le] at h₀
  exact h₀

theorem in_range {q : Term.Request}
    (g : Setup.Genuine a.b v) (hi : i ∈ a.test.labels) (ok : Roots.Valid a v i j E)
    (nd : t.Nodup) (allow : Term.Allowed a v q t.toFinset)
    (word : (s,r) ∈ Term.words a v q E)
    (main : CRT.modulus a.b i E (Term.primes (s,r) t.toFinset) ∈ Large.mainRange x)
    (late : r.length ≤ 10^12) : InRange x (E,s,t,r) := by
  have fp : 0 < Setup.F a.b i :=
    Nat.mul_pos (Setup.slopeRange a.b hi).1 ((Nat.zero_le _).trans_lt g.interval.2)
  have e := cheap_lengths fp (cheap_actual g hi ok nd allow word main)
  exact ⟨e.1,e.2,late⟩

theorem direct_range (g : Setup.Genuine a.b v) (hi : i ∈ a.test.labels)
    (big : Receipt.cut ≤ a.M) (sv : Term.ReservedSmall a v)
    (e : Roots.Expansion a v i j F c) (hr : row ∈ Cells.signedRows)
    (hy : y ∈ Price.pieces row.bins) (off : u = false → neg = true) :
    ∀ w ∈ pool a v i F (LogSwap.lists a.v y) x (Cells.tick (Price.actual row y))
      directEnd early u adapt neg, InRange x w := by
  rintro ⟨E,s,t,r⟩ hw
  obtain ⟨hE,ht,nd,gu,word,main⟩ := mem_pool.mp hw
  have vp : 0 < a.v := Length.logPower a.b big
  have allow := Term.allowed big sv hr hy ht
    (q:=branchRequest a (Cells.tick (Price.actual row y)) directEnd early u adapt t)
    (Slot.top_le _ _ _)
  apply in_range g hi (e.valid _ hE) nd allow word main
  have acc := (Slot.encode_accepted a v i E (Smooth.auxMod E) 1 s t r x
    (Cells.tick (Price.actual row y)) directEnd early u adapt neg).mpr ⟨nd,gu,word,main⟩
  have ht' : Slot.primes (Slot.encode (Smooth.auxMod E) 1 s t r) ∈ LogSwap.lists a.v y := by
    rw [Slot.encode_primes]
    exact ht
  exact (Slot.direct vp hr hy ht' off acc).1.long

theorem direct_lengths (g : Setup.Genuine a.b 1) (hi : i ∈ a.test.labels)
    (big : Receipt.cut ≤ a.M) (e : Roots.Expansion a 1 i j F c)
    (hr : row ∈ Cells.signedRows) (hy : y ∈ Price.pieces row.bins)
    (flags : Price.plus row = true → early = true ∧ u = true) :
    ∀ w ∈ pool a 1 i F (LogSwap.lists a.v y) x (Cells.tick (Price.actual row y))
      directEnd early u (Price.plus row) (!Price.plus row), InRange x w := by
  apply direct_range g hi big (Term.plain a (Length.logPower a.b big)) e hr hy
  intro h
  cases p : Price.plus row with
  | false => rfl
  | true => exact (Bool.false_ne_true (h.symm.trans (flags p).2)).elim

theorem reverse_range (g : Setup.Genuine a.b v) (hi : i ∈ a.test.labels)
    (vp : 0 < a.v) (e : Roots.Expansion a v i j F c) :
    ∀ w ∈ pool a v i F {[]} x reverseLevel reverseEnd true true false false, InRange x w := by
  rintro ⟨E,s,t,r⟩ hw
  obtain ⟨hE,ht,nd,gu,word,main⟩ := mem_pool.mp hw
  have eq := mem_singleton.mp ht
  subst t
  apply in_range g hi (e.valid _ hE) nd (Term.Allowed.empty ..) word main
  have acc := (Slot.encode_accepted a v i E (Smooth.auxMod E) 1 s [] r x
    reverseLevel reverseEnd true true false false).mpr ⟨nd,gu,word,main⟩
  exact (Slot.reverse vp acc).1.long

#print axioms length_price
#print axioms cheap_lengths
#print axioms cheap_actual
#print axioms in_range
#print axioms direct_range
#print axioms direct_lengths
#print axioms reverse_range
end Gap287.G41.HB.Blend
end
