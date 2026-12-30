import LocalLink
/-! A sufficient local certificate independent of existence of a solution.
Continuity of the full Jacobian transports a single common direction at
the center to the whole ball. It is deliberately not claimed necessary. -/
noncomputable section
set_option autoImplicit false
namespace RC.Direction
open Metric RC.Convergence RC.LocalLink
variable {P I M : Type} {T : ℕ} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [Fintype M]

theorem coordinate (v : Scores M) (i : M) : -v i ≤ violation v := by
  apply (le_max_left (-v i) 0).trans
  have h := Finset.single_le_sum (s := (Finset.univ : Finset M))
    (f := fun j => (max (-v j) 0)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have s := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (le_max_right _ _)] at s
  exact s

theorem scaled_step (v : Scores M) (J : P →L[ℝ] Scores M)
    (u : P) {κ : ℝ} (b : ‖u‖ ≤ κ) (inc : ∀ i, 1 ≤ J u i) :
    ∃ d ∈ admissible v J, ‖d‖ ≤ κ * violation v := by
  have pos := violation_nonneg v
  refine ⟨violation v • u,?_,?_⟩
  · intro i
    rw [map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    have inc' := mul_le_mul_of_nonneg_left (inc i) pos
    linarith [coordinate v i]
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg pos,mul_comm]
    exact mul_le_mul_of_nonneg_right b pos

variable (W : Window P I M T) {x₀ : P} {R L κ : ℝ}

theorem region_from_center (hL : 0 ≤ L)
    (branch : ∀ x ∈ closedBall x₀ R, W.Branch x)
    (lip : ∀ x ∈ closedBall x₀ R, ∀ z ∈ closedBall x₀ R, ‖W.jac x - W.jac z‖ ≤ L * ‖x - z‖)
    (u : P) (b : ‖u‖ ≤ κ) (inc : ∀ i, 1 + L * R * κ ≤ W.jac x₀ u i)
    (small : L * κ^2 / 2 * violation (W.score x₀) ≤ 1/2)
    (room : 2 * κ * violation (W.score x₀) < R) :
    W.Region x₀ R L κ := by
  have hk := (norm_nonneg u).trans b
  have hr : 0 ≤ R := le_trans (mul_nonneg (by positivity : 0 ≤ 2 * κ)
    (violation_nonneg _)) room.le
  refine ⟨hL,hk,branch,lip,?_,small,room⟩
  intro x hx
  apply scaled_step _ _ u b
  intro i
  have h := lip x₀ (mem_closedBall_self hr) x hx
  have near : ‖x₀ - x‖ ≤ R := by rw [← dist_eq_norm,dist_comm]; exact mem_closedBall.mp hx
  have bound := h.trans (mul_le_mul_of_nonneg_left near hL)
  have hu := ((W.jac x₀ - W.jac x).le_opNorm u).trans
    (mul_le_mul bound b (norm_nonneg _) (mul_nonneg hL hr))
  have hi := (PiLp.norm_apply_le _ i).trans hu
  rw [ContinuousLinearMap.sub_apply,PiLp.sub_apply,Real.norm_eq_abs] at hi
  linarith [le_trans (le_abs_self _) hi,inc i]

end RC.Direction
