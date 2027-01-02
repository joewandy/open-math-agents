import G41Inject
import G41SmallErrors

/-! Expand only after fixing a common pool of primes. The complement of
an error subset uses the exact pairing. In particular the empty subset
keeps the original lower cut on any long position. -/
noncomputable section
namespace Gap287.G41.Reference
open Finset Real Slots Univariate Pairing Collapse
open scoped Classical
set_option maxHeartbeats 2400000

variable (a : Main.Data) (E : Finset ℕ) (l r : Option ℕ)

def contribution (T : Finset ℕ) (z : Duo a) :=
  (∏ p ∈ T, delta E p (Rounding.owner z.1 p) (Rounding.owner z.2 p)) *
    term a E (pool a l r \ T) l r z

def subtotal (T : Finset ℕ) :=
  ∑ z ∈ area a l r, contribution a E l r T z

theorem fixed {z : Duo a} (h : z ∈ area a l r) :
    (∏ p ∈ Rounding.support z.1 ∪ Rounding.support z.2,
        Local.joint E p (Rounding.owner z.1 p) (Rounding.owner z.2 p)) =
      ∏ p ∈ pool a l r, Local.joint E p (Rounding.owner z.1 p) (Rounding.owner z.2 p) := by
  have s := onPool h
  apply prod_subset (union_subset s.1 s.2)
  intro p hp hn
  have pr := primes p hp
  have q := mem_product.mp h
  rw [(Rounding.owner_none (Rounding.rowSquarefree q.1) pr).mpr
      (fun x => hn (mem_union_left _ x)),
    (Rounding.owner_none (Rounding.rowSquarefree q.2) pr).mpr
      (fun x => hn (mem_union_right _ x))]
  exact (Pairing.zero E p).2

theorem expansion :
    Local.model a.b.k a.v a.R E l r =
      ∑ T ∈ (pool a l r).powerset, subtotal a E l r T := by
  unfold Local.model subtotal
  conv_rhs => rw [sum_comm,area,sum_product]
  refine sum_congr rfl ?_
  intro m hm
  refine sum_congr rfl ?_
  intro n hn
  have h : (m,n) ∈ area a l r := mem_product.mpr ⟨hm,hn⟩
  have e (p : ℕ) : Local.joint E p (Rounding.owner m p) (Rounding.owner n p) =
      delta E p (Rounding.owner m p) (Rounding.owner n p) +
        ref E p (Rounding.owner m p) (Rounding.owner n p) := by
    rw [delta,sub_add_cancel]
  have w := fixed a E l r h
  dsimp only at w
  rw [w]
  simp only [e]
  rw [prod_add,mul_sum]
  exact sum_congr rfl (fun T _ => by unfold contribution term primePair;ring)

variable {a E l r}

theorem leading (u : Estimates a) (ec : E.card ≤ 2) (l r : Option ℕ) :
    Slots.base a E l r - Slots.base a E l r / 10^9 -
      (2*(a.b.k:ℝ))^2 / Setup.Z a.b.k * Slots.top a E l r ≤ subtotal a E l r ∅ ∧
    subtotal a E l r ∅ ≤ Slots.base a E l r := by
  have h := Inject.upper (l := l) (r := r) u E (empty_subset _)
  simp only [card_empty,pow_zero,one_mul,sdiff_empty,Inject.total,if_true] at h
  simp only [subtotal,contribution,prod_empty,sdiff_empty,one_mul]
  exact ⟨(Slots.massBounds u ec l r).1.trans (Retain.lower u E l r),h⟩

theorem other (u : Estimates a) (ec : E.card ≤ 2) {T : Finset ℕ}
    (h : T ∈ (pool a l r).powerset.erase ∅) :
    |subtotal a E l r T| ≤ (∏ p ∈ T, SmallErrors.price a.b.k p) * Slots.top a E l r := by
  obtain ⟨nt,ht⟩ := mem_erase.mp h
  have t := mem_powerset.mp ht
  have q := Inject.upper u E t
  rw [Inject.total,if_neg nt] at q
  have s := (SmallErrors.reserve a.b.size).1
  have nn (z) (hz : z ∈ area a l r) := Collapse.nn u hz (sdiff_subset (t := T)) E
  have d (z : Duo a) :
      |∏ p ∈ T, delta E p (Rounding.owner z.1 p) (Rounding.owner z.2 p)| ≤
        ∏ p ∈ T, 10/(p:ℝ)^2 := by
    rw [abs_prod]
    exact prod_le_prod (fun _ _ => abs_nonneg _) fun p hp =>
      Pairing.bound ec (s.trans (rough u p (t hp)).le) _ _
  have g : 0 ≤ ∏ p ∈ T, 10/(p:ℝ)^2 := prod_nonneg fun _ _ => by positivity
  unfold subtotal
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left q g).trans ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro z hz
    rw [contribution,abs_mul,abs_of_nonneg (nn z hz)]
    exact mul_le_mul_of_nonneg_right (d z) (nn z hz)
  · simp only [SmallErrors.price,prod_mul_distrib,prod_const]
    exact le_of_eq (by ring)

theorem massOrder (u : Estimates a) (E : Finset ℕ) (l r : Option ℕ) :
    0 ≤ Slots.base a E l r ∧ Slots.base a E l r ≤ Slots.top a E l r := by
  have p := (u.support (label (k := a.b.k) E l r)).nn
  have q := dominant a (label (k := a.b.k) E l r) u.hp
  refine ⟨Truncation.totalNonneg p,?_⟩
  exact prod_le_prod (fun i _ => Truncation.massNonneg p i)
    (fun i _ => sum_le_sum_of_subset_of_nonneg (q.sub i) fun _ h _ => q.nn i _ h)

theorem close (u : Estimates a) (E : Finset ℕ) (ec : E.card ≤ 2) (l r : Option ℕ) :
    |Local.model a.b.k a.v a.R E l r - Slots.base a E l r| ≤ 0.00000001*Slots.top a E l r := by
  have g := massOrder u E l r
  have pos := g.1.trans g.2
  have rp := mul_le_mul_of_nonneg_right (SmallErrors.reserve a.b.size).2.1 pos
  have q := SmallErrors.total (P := pool a l r) a.b.size (rough u)
  have tail : |∑ T ∈ (pool a l r).powerset.erase ∅, subtotal a E l r T| ≤
      2/10^10*Slots.top a E l r := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right q pos)
    rw [sum_mul]
    exact sum_le_sum fun _ h => other u ec h
  rw [expansion,← add_sum_erase _ _ (show ∅ ∈ (pool a l r).powerset by simp)]
  obtain ⟨b,c⟩ := leading u ec l r
  obtain ⟨x,y⟩ := abs_le.mp tail
  rw [abs_le]
  constructor <;> linarith only [g.2,pos,rp,b,c,x,y]

#print axioms fixed
#print axioms expansion
#print axioms leading
#print axioms other
#print axioms massOrder
#print axioms close
end Gap287.G41.Reference
