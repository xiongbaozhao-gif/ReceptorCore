import Weighted
import LocalLink

/-!
The first-order version of the stack in sections 3.2.6 and 4.2.2.
Time indices t : Fin T refer to post-update states at t+1.
-/
set_option autoImplicit false
noncomputable section
namespace RC.Reachable
open RC.Weighted RC.LocalLink
open scoped RealInnerProductSpace Topology

variable {P I M : Type} {T : ℕ} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [Fintype I] (W : Window P I M T)

abbrev Stack (I : Type) (T : ℕ) := EuclideanSpace ℝ (Fin T × I)

def pack : ((Fin T × I) → ℝ) →L[ℝ] Stack I T :=
  (EuclideanSpace.equiv (Fin T × I) ℝ).symm.toContinuousLinearMap

def trajectory (θ : P) : Stack I T := pack (fun j => W.path θ (j.1.val+1) j.2)

def response (θ : P) : P →L[ℝ] Stack I T :=
  pack.comp (ContinuousLinearMap.pi (fun j : Fin T × I =>
    (ContinuousLinearMap.proj j.2).comp (W.L θ (j.1.val+1))))

theorem stack_entry (θ d : P) (t : Fin T) (i : I) :
    response W θ d (t,i) = W.L θ (t.val+1) d i := rfl

theorem derivative (θ : P) (h : W.Branch θ) :
    HasFDerivAt (trajectory W) (response W θ) θ := by
  have ht : HasFDerivAt (fun p (j : Fin T × I) => W.path p (j.1.val+1) j.2)
      (ContinuousLinearMap.pi (fun j : Fin T × I =>
      (ContinuousLinearMap.proj j.2).comp (W.L θ (j.1.val+1)))) θ := by
    apply hasFDerivAt_pi'.mpr
    intro j
    let pr : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j.2
    exact pr.hasFDerivAt.comp θ (W.state_derivative θ h (j.1.val+1) j.1.isLt)
  exact pack.hasFDerivAt.comp θ ht

theorem expansion (θ : P) (h : W.Branch θ) :
    (fun d => trajectory W (θ+d) - trajectory W θ - response W θ d)
      =o[𝓝 0] fun d => d :=
  hasFDerivAt_iff_isLittleO_nhds_zero.mp (derivative W θ h)

variable [FiniteDimensional ℝ P]

/-- The geometry applies to the derivative of the actual stack on this branch.
The minimizer and the value in the statement are for its linearized constraint. -/
theorem rollout_minimum {Q : P →ₗ[ℝ] P} (q : SPD Q) (θ : P) (h : W.Branch θ)
    (z : Stack I T) (attainable : ∃ d, response W θ d = z) :
    let L := (fderiv ℝ (trajectory W) θ).toLinearMap
    let d := step q L z
    L = (response W θ).toLinearMap ∧ L d = z ∧
      ⟪Q d,d⟫ = ⟪z,pinv q L z⟫ ∧
      ∀ v, L v = z → ⟪z,pinv q L z⟫ ≤ ⟪Q v,v⟫ ∧
        (⟪Q v,v⟫ = ⟪z,pinv q L z⟫ ↔ v = d) := by
  rw [(derivative W θ h).fderiv]
  exact ⟨rfl,weighted_solution q (response W θ).toLinearMap attainable⟩

section Variational
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E]
    {Q : E →ₗ[ℝ] E}

def lagrangian (Q : E →ₗ[ℝ] E) (X : E →ₗ[ℝ] F) (r μ : F) (d : E) :=
  ⟪Q d,d⟫ / 2 + ⟪μ,r - X d⟫

theorem lagrangian_expansion (q : SPD Q) (X : E →ₗ[ℝ] F)
    (r μ : F) (d h : E) (t : ℝ) :
    lagrangian Q X r μ (d+t • h) =
      lagrangian Q X r μ d + t * ⟪Q d - transpose X μ,h⟫ + t*t*(⟪Q h,h⟫/2) := by
  have h1 : ⟪Q h,d⟫ = ⟪Q d,h⟫ := by rw [q.symm h,real_inner_comm]
  unfold lagrangian
  simp only [map_add,map_smul,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,transpose_pair,h1]
  rw [real_inner_comm (X h) μ]
  ring

theorem lagrangian_derivative (q : SPD Q) (X : E →ₗ[ℝ] F) (r μ : F) (d h : E) :
    HasDerivAt (fun t : ℝ => lagrangian Q X r μ (d+t • h))
      ⟪Q d - transpose X μ,h⟫ 0 := by
  have hid := hasDerivAt_id' (0 : ℝ)
  have hh := ((hid.mul_const ⟪Q d - transpose X μ,h⟫).const_add
      (lagrangian Q X r μ d)).add ((hid.mul hid).mul_const (⟪Q h,h⟫/2))
  simp only [lagrangian_expansion q X]
  simpa using hh

theorem stationary_iff (q : SPD Q) (X : E →ₗ[ℝ] F) (r μ : F) (d : E) :
    (∀ h, HasDerivAt (fun t : ℝ => lagrangian Q X r μ (d+t • h)) 0 0) ↔
      Q d = transpose X μ := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    exact (lagrangian_derivative q X r μ d _).unique (h _)
  · intro e h
    have hd := lagrangian_derivative q X r μ d h
    rwa [e,sub_self,inner_zero_left] at hd

theorem multiplier_equations (q : SPD Q) (X : E →ₗ[ℝ] F) (r μ : F) (d : E) :
    Q d = transpose X μ ∧ X d = r ↔
      d = invert q (transpose X μ) ∧ gram q X μ = r := by
  constructor
  · rintro ⟨hs,hf⟩
    have eq := q.inj (hs.trans (invert_spec q _).symm)
    exact ⟨eq,by rw [gram_apply,← eq,hf]⟩
  · rintro ⟨rfl,h⟩
    exact ⟨invert_spec q _,h⟩

theorem identity_metric (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    SPD (LinearMap.id : E →ₗ[ℝ] E) :=
  ⟨fun _ _ => rfl, fun _ h => real_inner_self_pos.mpr h⟩

/-- The rectangular pseudoinverse Xᵀ (X Xᵀ)†. -/
def rectangular (X : E →ₗ[ℝ] F) : F →ₗ[ℝ] E :=
  (transpose X).comp (pinv (identity_metric E) X)

theorem identity_solution (X : E →ₗ[ℝ] F) (z : F) :
    step (identity_metric E) X z = rectangular X z :=
  step_stationary (identity_metric E) X z

theorem left_rectangular (X : E →ₗ[ℝ] F) (z : F) :
    X (rectangular X z) = project X z := by
  rw [← identity_solution]
  exact gram_pinv (identity_metric E) X z

theorem rectangular_penrose (X : E →ₗ[ℝ] F) :
    let H := rectangular X
    (∀ x, X (H (X x)) = X x) ∧
    (∀ z, H (X (H z)) = H z) ∧
    (∀ u v, ⟪X (H u),v⟫ = ⟪u,X (H v)⟫) ∧
    (∀ x y, ⟪H (X x),y⟫ = ⟪x,H (X y)⟫) := by
  dsimp only
  refine ⟨fun x => ?_, fun z => ?_, fun u v => ?_, fun x y => ?_⟩
  · rw [left_rectangular,project_reachable X ⟨x,rfl⟩]
  · rw [left_rectangular]
    have e := (penrose (identity_metric E) X).2.1 z
    change pinv _ _ (gram _ _ (pinv _ _ z)) = _ at e
    rw [gram_pinv] at e
    exact congrArg (transpose X) e
  · rw [left_rectangular,left_rectangular]
    exact (LinearMap.range X).inner_orthogonalProjection_left_eq_right u v
  · rw [real_inner_comm (rectangular X (X y)) x]
    change ⟪transpose X (pinv _ _ (X x)),y⟫ = ⟪transpose X (pinv _ _ (X y)),x⟫
    rw [transpose_pair,transpose_pair,real_inner_comm (pinv _ _ (X x)) (X y)]
    exact geometry_symmetric (identity_metric E) X ⟨x,rfl⟩ ⟨y,rfl⟩

theorem ordinary_minimum (X : E →ₗ[ℝ] F) {r : F} (ok : r ∈ LinearMap.range X) :
    X (rectangular X r) = r ∧
    ∀ d, X d = r → ‖rectangular X r‖ ^ 2 ≤ ‖d‖ ^ 2 ∧
      (‖d‖ ^ 2 = ‖rectangular X r‖ ^ 2 ↔ d = rectangular X r) := by
  have sol := weighted_solution (identity_metric E) X ok
  rw [identity_solution] at sol
  obtain ⟨eq, val, h⟩ := sol
  refine ⟨eq,fun d hd => ?_⟩
  have a := h d hd
  rw [← val] at a
  simpa only [LinearMap.id_apply,real_inner_self_eq_norm_sq] using a

/-- Exact elimination of free parameter increments in a first-order problem.
The set B may encode arbitrary constraints on the displaced trajectory.
Side conditions directly on d require the separate feasibility test in the paper. -/
theorem target_minimum {Q : E →ₗ[ℝ] E} (q : SPD Q) (L : E →ₗ[ℝ] F)
    (x₀ : F) (B : Set F) {z : F} (hz : z ∈ LinearMap.range L) :
    Optimization.Minimizes {y | y ∈ LinearMap.range L ∧ x₀+y ∈ B}
      (fun y => ⟪y,pinv q L y⟫ / 2) z ↔
    Optimization.Minimizes {d | x₀+L d ∈ B}
      (fun d => ⟪Q d,d⟫ / 2) (step q L z) := by
  obtain ⟨ok,val,_⟩ := weighted_solution q L hz
  constructor
  · rintro ⟨⟨_,bz⟩,best⟩
    refine ⟨?_, fun v hv => ?_⟩
    · change x₀ + L (step q L z) ∈ B
      rwa [ok]
    · dsimp only
      rw [val]
      exact (best (L v) ⟨⟨v,rfl⟩,hv⟩).trans
        (div_le_div_of_nonneg_right
          ((weighted_solution q L (z := L v) ⟨v,rfl⟩).2.2 v rfl).1 (by norm_num))
  · rintro ⟨bz,best⟩
    refine ⟨⟨hz,?_⟩,fun y hy => ?_⟩
    · change x₀ + L (step q L z) ∈ B at bz
      rwa [ok] at bz
    · have h := best (step q L y) (by
        change x₀ + L (step q L y) ∈ B
        rw [(step_iff q L y).mpr hy.1]
        exact hy.2)
      simpa only [val,energy q L hy.1] using h

end Variational
end RC.Reachable
end
