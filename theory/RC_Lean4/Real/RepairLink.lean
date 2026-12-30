import Certificate
import InverseLink
import Mathlib.Data.Fintype.Sum

/-! The antecedent "outer" in (4.2) is substantive. For a fixed set of
predecessors we construct a valid relaxation from actual physical rows.
For arbitrary varying trajectories a separate covering argument is needed. -/
set_option autoImplicit false
noncomputable section
namespace RC.RepairLink
open RC.Trajectory RC.InverseLink RC.Certificate
variable {I A J K R : Type}

section Rational
variable [Fintype I] [Fintype J]

/-- Rational input and rational multipliers can rule out even real solutions.
These casts are exact, with no rounding of real-valued coefficients. -/
theorem rational_to_real (M : I → J → ℚ) (b p : I → ℚ)
    (nonneg : ∀ i, 0 ≤ p i) (null : ∀ j, tmul M p j = 0) (gap : 0 < -dot p b) :
    ¬ ∃ x : J → ℝ, ∀ i, mul (fun i j => (M i j : ℝ)) x i ≤ (b i : ℝ) := by
  intro h
  apply supported_conflict (A := fun i j => (M i j : ℝ))
    (p := fun i => (p i : ℝ)) (b := fun i => (b i : ℝ))
  · intro i
    exact_mod_cast nonneg i
  · intro j
    unfold tmul
    have e := congrArg (Rat.castHom ℝ) (null j)
    simpa only [tmul,map_sum,map_mul,map_zero] using e
  · have e := Rat.cast_pos (K := ℝ) |>.mpr gap
    change 0 < (Rat.castHom ℝ) (- ∑ i, p i * b i) at e
    simpa only [dot,map_neg,map_sum,map_mul] using e
  · exact ⟨h.choose,fun i _ => h.choose_spec i⟩

end Rational

/-- One selected row, possibly a strict subset of all the time coordinates.
upper=true means the upper inequality, enabled unless the target equals +1.
upper=false enables the lower one unless the target equals -1. -/
structure Point (I A : Type) where
  state : I → ℝ
  input : A → ℝ
  node : I
  value : ℝ
  upper : Bool
  enabled : if upper then value ≠ 1 else value ≠ -1

variable [Fintype I] [Fintype A] [Fintype J] [Fintype K]
variable (D : Encoding I A (J ⊕ K)) (P : R → Point I A)

def signed (upper : Bool) (x : ℝ) := if upper then x else -x

def left (r : R) (j : J) :=
  signed (P r).upper (design D (P r).input (P r).state (P r).node (.inl j))

def right (r : R) :=
  signed (P r).upper ((P r).value - bias D (P r).input (P r).state (P r).node)

def change (r : R) (k : K) :=
  -signed (P r).upper (design D (P r).input (P r).state (P r).node (.inr k))

def Hits (x : J → ℝ) (y : K → ℝ) : Prop :=
  ∀ r, clip (physical D (Sum.elim x y) (P r).input (P r).state (P r).node) = (P r).value

theorem lifted_rows {x : J → ℝ} {y : K → ℝ} (h : Hits D P x y) :
    ∀ r, mul (left D P) x r ≤ right D P r + mul (change D P) y r := by
  intro r
  have a := h r
  have bound := clip_range (physical D (Sum.elim x y) (P r).input (P r).state (P r).node)
  rw [a] at bound
  rw [physical_affine,clip_preimage,linear_halfspaces _ _ _ bound.1 bound.2] at a
  simp only [lin,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] at a
  have en := (P r).enabled
  cases e : (P r).upper with
  | true =>
    simp only [e,if_true] at en
    simp only [mul,dot,left,right,change,signed,e,if_true,neg_mul,Finset.sum_neg_distrib]
    linarith [a.2 en]
  | false =>
    simp only [e,Bool.false_eq_true,if_false] at en
    simp only [mul,dot,left,right,change,signed,e,Bool.false_eq_true,if_false,neg_mul,
      neg_neg,Finset.sum_neg_distrib]
    linarith [a.1 en]

variable [Fintype R]
theorem necessary_edit (p : R → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hz : ∀ j, tmul (left D P) p j = 0) (x : J → ℝ) (y : K → ℝ) (h : Hits D P x y) :
    -dot p (right D P) ≤ dot (tmul (change D P) p) y :=
  repair_cut hp hz y ⟨x,lifted_rows D P h⟩

theorem no_unedited_realization (p : R → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hz : ∀ j, tmul (left D P) p j = 0) (gap : 0 < -dot p (right D P)) :
    ¬ ∃ x, Hits D P x 0 := by
  rintro ⟨x,h⟩
  have e := necessary_edit D P p hp hz x 0 h
  simp only [dot,Pi.zero_apply,mul_zero,Finset.sum_const_zero] at e
  exact (not_le_of_gt gap) e

end RC.RepairLink
