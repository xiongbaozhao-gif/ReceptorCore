import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Equation (4.2). The certificate works over the reals and the rationals.
The lifting assumption explicitly states which original feasible points must
be covered. A repair cut is only a necessary condition. -/
set_option autoImplicit false
noncomputable section
namespace RC.Certificate
variable {I J K X : Type} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable [Fintype I] [Fintype J] [Fintype K]

def dot (x y : I → F) := ∑ i, x i * y i
def mul (A : I → J → F) (x : J → F) (i : I) := dot (A i) x
def tmul (A : I → J → F) (p : I → F) (j : J) := ∑ i, p i * A i j

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem transpose (A : I → J → F) (x : J → F) (p : I → F) :
    dot p (mul A x) = dot (tmul A p) x := by
  simp only [dot,mul,tmul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem weighted {u b p : I → F} (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i, p i ≠ 0 → u i ≤ b i) : dot p u ≤ dot p b := by
  apply Finset.sum_le_sum
  intro i _
  by_cases z : p i = 0
  · simp [z]
  exact mul_le_mul_of_nonneg_left (h i z) (hp i)

theorem supported_conflict {A : I → J → F} {b p : I → F}
    (hp : ∀ i, 0 ≤ p i) (hz : ∀ j, tmul A p j = 0) (gap : 0 < -dot p b) :
    ¬ ∃ x, ∀ i, p i ≠ 0 → mul A x i ≤ b i := by
  rintro ⟨x, hx⟩
  have h := weighted (u := mul A x) hp hx
  rw [transpose] at h
  have h0 : dot (tmul A p) x = 0 := by simp [dot,hz]
  rw [h0] at h
  exact (not_lt_of_ge h) (neg_pos.mp gap)

theorem outer_infeasible {A : I → J → F} {b p : I → F}
    {legal : X → Prop} (lift : ∀ s, legal s → ∃ x, ∀ i, mul A x i ≤ b i)
    (hp : ∀ i, 0 ≤ p i) (hz : ∀ j, tmul A p j = 0) (gap : 0 < -dot p b) :
    ¬ ∃ s, legal s := by
  rintro ⟨s, hs⟩
  obtain ⟨x,hx⟩ := lift s hs
  exact supported_conflict hp hz gap ⟨x, fun i _ => hx i⟩

theorem repair_cut {A : I → J → F} {D : I → K → F} {b p : I → F}
    (hp : ∀ i, 0 ≤ p i) (hz : ∀ j, tmul A p j = 0)
    (y : K → F) (feas : ∃ x, ∀ i, mul A x i ≤ b i + mul D y i) :
    -dot p b ≤ dot (tmul D p) y := by
  obtain ⟨x,hx⟩ := feas
  have h := weighted (u := mul A x) (b := fun i => b i + mul D y i) hp (fun i _ => hx i)
  have sum : dot p (fun i => b i + mul D y i) = dot p b + dot p (mul D y) := by
    simp only [dot,mul_add,Finset.sum_add_distrib]
  rw [transpose,sum,transpose] at h
  have h0 : dot (tmul A p) x = 0 := by simp [dot,hz]
  rw [h0] at h
  exact neg_le_iff_add_nonneg.mpr (by rw [add_comm]; exact h)

/-- A verified residual enclosure is enough. err can include a row-wise
allowance for the outward approximation of the right-hand side. -/
theorem residual_conflict {A : I → J → F} {b p err : I → F} {u r : J → F}
    (hp : ∀ i, 0 ≤ p i) (res : ∀ j, |tmul A p j| ≤ r j)
    (gap : dot r u < -(dot p b + dot p err)) :
    ¬ ∃ x, (∀ j, |x j| ≤ u j) ∧ ∀ i, mul A x i ≤ b i + err i := by
  rintro ⟨x,hx,hb⟩
  have h := weighted (u := mul A x) (b := fun i => b i + err i) hp (fun i _ => hb i)
  have hsum : dot p (fun i => b i + err i) = dot p b + dot p err := by
    simp only [dot,mul_add,Finset.sum_add_distrib]
  rw [transpose,hsum] at h
  have bound : -dot (tmul A p) x ≤ dot r u := by
    unfold dot
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j _
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul (res j) (hx j) (abs_nonneg _) ((abs_nonneg _).trans (res j))
  exact (not_lt_of_ge (le_trans (neg_le_neg h) bound)) gap

omit [Fintype I] [Fintype J] [Fintype K] in
theorem bilinear_envelope {x y a b c d : F} (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hd : y ≤ d) :
    (a*y + c*x - a*c ≤ x*y) ∧ (b*y + d*x - b*d ≤ x*y) ∧
    (x*y ≤ b*y + c*x - b*c) ∧ (x*y ≤ a*y + d*x - a*d) := by
  refine ⟨?_,?_,?_,?_⟩
  · linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc)]
  · linarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hd)]
  · linarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)]
  · linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd)]

end RC.Certificate
