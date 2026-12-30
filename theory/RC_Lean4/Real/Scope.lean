import Bridge
import Sensitivity

/-! Identifications and a boundary of the decomposition statement in §3.2. -/
noncomputable section
set_option autoImplicit false
namespace RC.Scope

theorem same_clip : Sensitivity.clip = Trajectory.clip :=
  funext (fun x => Bridge.clip_eq x)

theorem diagonal_case {I A : Type} [Fintype I] [Fintype A] [DecidableEq I]
    (G : I → A → ℝ) (u : A → ℝ) (h : I → ℝ) (i : I) :
    Trajectory.modulation (fun a i j => if i = j then G i a else 0) u h i =
      Trajectory.mv G u i * h i := by
  simp only [Trajectory.modulation,Trajectory.mv,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A uniform family of coupled positive definite metrics. -/
def Q (c x y : ℝ) := x^2 + y^2 + c*(x+y)^2

theorem definite {c x y : ℝ} (hc : 0 < c) (d : x ≠ 0 ∨ y ≠ 0) : 0 < Q c x y := by
  unfold Q
  have h := mul_nonneg hc.le (sq_nonneg (x+y))
  rcases d with h₁|h₂
  · linarith [sq_pos_of_ne_zero h₁,sq_nonneg y]
  · linarith [sq_pos_of_ne_zero h₂,sq_nonneg x]

/-- For all nonnegative lower bounds, the nodewise solutions of the two
one-dimensional projections give a global solution even for this coupled cost. -/
theorem independent_optimum {c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∀ x, a ≤ x → a^2 ≤ x^2) ∧ (∀ y, b ≤ y → b^2 ≤ y^2) ∧
    ∀ x y, a ≤ x → b ≤ y → Q c a b ≤ Q c x y := by
  have mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → x^2 ≤ y^2 :=
    fun _ _ x y => pow_le_pow_left₀ x y _
  refine ⟨fun x => mono a x ha,fun y => mono b y hb,?_⟩
  intro x y hx hy
  exact add_le_add (add_le_add (mono _ _ ha hx) (mono _ _ hb hy))
    (mul_le_mul_of_nonneg_left (mono _ _ (add_nonneg ha hb) (add_le_add hx hy)) hc.le)

theorem not_separable {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ¬ ∃ f g : ℝ → ℝ, ∀ x y, a ≤ x → b ≤ y → Q c x y = f x + g y := by
  rintro ⟨f,g,h⟩
  have e := h a b le_rfl le_rfl
  have e₁ := h (a+1) b (by linarith) le_rfl
  have e₂ := h a (b+1) le_rfl (by linarith)
  have e₃ := h (a+1) (b+1) (by linarith) (by linarith)
  unfold Q at e e₁ e₂ e₃
  linarith

theorem transfer_invariant {X Y A C : Type} (f : X → A → X) (g : Y → A → Y)
    (o : X → C) (r : Y → C) (R : X → Y → Prop)
    (init : X) (ref : Y) (aligned : R init ref)
    (preserve : ∀ x y, R x y → ∀ a, R (f x a) (g y a))
    (matchReadout : ∀ x y, R x y → o x = r y) (w : List A) :
    R (run f init w) (run g ref w) ∧ o (run f init w) = r (run g ref w) := by
  induction w generalizing init ref with
  | nil => exact ⟨aligned,matchReadout _ _ aligned⟩
  | cons a w ih => exact ih _ _ (preserve _ _ aligned a)

end RC.Scope
