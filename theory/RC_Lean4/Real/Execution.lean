import Protocol
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Ring

/-! Section 4, continuous realization. X includes any readout memory and
protocol state. The metric space Z is shared by all representations. -/
set_option autoImplicit false
noncomputable section
namespace RC.Execution
open RC.Protocol
variable {X X' Z A C : Type} [PseudoMetricSpace Z]

theorem step_bound {π : X → Z} {F : X → X} {T : Z → Z} {D : Set X}
    {η L : ℝ} (sim : ∀ x ∈ D, dist (π (F x)) (T (π x)) ≤ η)
    (lip : ∀ z y, dist (T z) (T y) ≤ L * dist z y) (x : X) (hx : x ∈ D) (z : Z) :
    dist (π (F x)) (T z) ≤ L * dist (π x) z + η := by
  rw [add_comm]
  exact (dist_triangle _ (T (π x)) _).trans (add_le_add (sim x hx) (lip _ _))

theorem error_recurrence (π : X → Z) (F : A → X → X) (T : A → Z → Z) (D : Set X)
    (η L : A → ℝ) (invariant : ∀ a x, x ∈ D → F a x ∈ D)
    (sim : ∀ a x, x ∈ D → dist (π (F a x)) (T a (π x)) ≤ η a)
    (lip : ∀ a z y, dist (T a z) (T a y) ≤ L a * dist z y)
    (input : ℕ → A) (H : ℕ → X) (z : ℕ → Z)
    (start : H 0 ∈ D) (realized : ∀ n, H (n+1) = F (input n) (H n))
    (reference : ∀ n, z (n+1) = T (input n) (z n)) :
    ∀ n, H n ∈ D ∧ dist (π (H (n+1))) (z (n+1)) ≤
      L (input n) * dist (π (H n)) (z n) + η (input n) := by
  have h : ∀ n, H n ∈ D := by
    intro n
    induction n with
    | zero => exact start
    | succ n ih => rw [realized]; exact invariant _ _ ih
  intro n
  refine ⟨h n,?_⟩
  rw [realized,reference]
  exact step_bound (π := π) (F := F _) (T := T _) (sim (input n)) (lip (input n)) _ (h n) _

/-- A structural edit may change the dimension of the physical state. -/
theorem alignment_jump (π : X → Z) (π' : X' → Z) {x : X} {y : X'} {z : Z}
    {j e : ℝ} (align : dist (π' y) (π x) ≤ j) (old : dist (π x) z ≤ e) :
    dist (π' y) z ≤ e + j := by
  rw [add_comm]
  exact (dist_triangle _ (π x) _).trans (add_le_add align old)

/-- A recursively computed error budget stays valid, including the edit times. -/
theorem budget (e b L η jump : ℕ → ℝ) (init : e 0 ≤ b 0) (sign : ∀ t, 0 ≤ L t)
    (step : ∀ t, e (t+1) ≤ L t * e t + η t + jump t)
    (rec : ∀ t, b (t+1) = L t * b t + η t + jump t) : ∀ t, e t ≤ b t := by
  intro t
  induction t with
  | zero => exact init
  | succ t ih =>
    rw [rec]
    exact (step t).trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ih (sign t)) le_rfl) le_rfl)

theorem score_bound (π : X → Z) (f : Z → ℝ) (s : X → ℝ) (x : X) (z : Z)
    {ξ K e : ℝ} (hk : 0 ≤ K) (he : dist (π x) z ≤ e)
    (approx : |s x - f (π x)| ≤ ξ)
    (lip : ∀ v w, |f v - f w| ≤ K * dist v w) : |s x - f z| ≤ ξ + K * e :=
  (abs_sub_le _ (f (π x)) _).trans
    (add_le_add approx ((lip _ _).trans (mul_le_mul_of_nonneg_left he hk)))

theorem margin_transfer {s ideal ξ K : C → ℝ} {e : ℝ} (y : C)
    (err : ∀ c, |s c - ideal c| ≤ ξ c + K c * e)
    (gap : ∀ c, c ≠ y → ξ y + ξ c + (K y + K c) * e < ideal y - ideal c) :
    ∀ c, c ≠ y → s c < s y := by
  intro c ne
  linarith [(abs_le.mp (err y)).1, (abs_le.mp (err c)).2, gap c ne]

/-- The threshold errors are for the pass residual q - ρ and so include
any error in the threshold itself. For a stop symbol use some stop. -/
theorem correct_symbol {q ρ s ideal ξ K : C → ℝ} {e passError refPass : ℝ}
    {y : C} {out : Option C} (valid : Valid q ρ s out)
    (passBound : |(q y - ρ y) - refPass| ≤ passError) (passes : refPass + passError ≤ 0)
    (err : ∀ c, |s c - ideal c| ≤ ξ c + K c * e)
    (gap : ∀ c, c ≠ y → ξ y + ξ c + (K y + K c) * e < ideal y - ideal c) :
    out = some y := by
  apply strict_decodes valid
  exact ⟨by linarith [(abs_le.mp passBound).2],fun c h _ => margin_transfer y err gap c h⟩

theorem correct_silence {q ρ s ideal err : C → ℝ} {out : Option C} (valid : Valid q ρ s out)
    (bound : ∀ c, |(q c - ρ c) - ideal c| ≤ err c) (outside : ∀ c, err c < ideal c) :
    out = none := by
  apply strict_decodes valid
  intro c
  linarith [(abs_le.mp (bound c)).1, outside c]

end RC.Execution
