import LocalLink

/-!
§§3.2.5, 3.2.6 and 4.2.2. Identifies the derivative blocks in (3.2)
with the physical matrices at the same parameter, expands the first three
steps, and proves the trajectory remainder and the tangent-range statement.
-/
set_option autoImplicit false
noncomputable section
namespace RC.ResponseDetail
open RC.Sensitivity RC.LocalLink RC.Convergence Asymptotics
open scoped Topology

variable {I A P M : Type} {T : ℕ} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

section Physical
variable [Fintype I] [Fintype A]
variable (F : Weights P I A)

/-- State block of the true drive at fixed input. -/
def matrix (u : A → ℝ) (θ : P) : State I →L[ℝ] State I :=
  ContinuousLinearMap.pi (fun i =>
    ∑ j, (F.W θ i j + ∑ a, u a * F.B θ a i j) •
      (ContinuousLinearMap.proj j : State I →L[ℝ] ℝ))

omit [NormedAddCommGroup P] [InnerProductSpace ℝ P] in
theorem matrix_apply (u : A → ℝ) (θ : P) (x : State I) (i : I) :
    matrix F u θ x i = ∑ j, (F.W θ i j + ∑ a, u a * F.B θ a i j) * x j := by
  simp [matrix,ContinuousLinearMap.sum_apply]

omit [NormedAddCommGroup P] [InnerProductSpace ℝ P] in
theorem drive_state (u : A → ℝ) (θ : P) (x : State I) :
    HasFDerivAt (fun s => F.drive u (s,θ)) (matrix F u θ) x := by
  have affine : (fun s => F.drive u (s,θ)) =
      fun s => matrix F u θ s + Trajectory.mv (F.E θ) u := by
    funext s i
    rw [Weights.drive, Trajectory.fixed_input_affine, Pi.add_apply,matrix_apply]
  rw [affine]
  exact (matrix F u θ).hasFDerivAt.add_const _

/-- The same matrix is the first block of the *joint* derivative. -/
theorem state_block (u : A → ℝ) (θ : P) (s : State I) (smooth : F.SmoothAt θ) :
    (fderiv ℝ (F.drive u) (s,θ)).comp (ContinuousLinearMap.inl ℝ (State I) P) =
      matrix F u θ := by
  have ins : HasFDerivAt (fun x : State I => (x,θ)) (ContinuousLinearMap.inl ℝ (State I) P) s :=
    (hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const θ s)
  have h := (F.joint_differentiable θ smooth u s).hasFDerivAt.comp
    (f := fun x => (x,θ)) s ins
  exact h.unique (drive_state F u θ s)

/-- The second block differentiates with state and input held fixed. -/
theorem parameter_block (u : A → ℝ) (θ : P) (s : State I) (smooth : F.SmoothAt θ) :
    (fderiv ℝ (F.drive u) (s,θ)).comp (ContinuousLinearMap.inr ℝ (State I) P) =
      fderiv ℝ (fun p => F.drive u (s,p)) θ := by
  have ins : HasFDerivAt (fun p : P => (s,p)) (ContinuousLinearMap.inr ℝ (State I) P) θ :=
    (hasFDerivAt_const (𝕜 := ℝ) s θ).prodMk (hasFDerivAt_id θ)
  have h := (F.joint_differentiable θ smooth u s).hasFDerivAt.comp
    (f := fun p => (s,p)) θ ins
  exact h.fderiv.symm

theorem physical_blocks (entry : State I) (u : ℕ → A → ℝ)
    (read : History I T × P → Scores M) (θ : P) (smooth : F.SmoothAt θ)
    (t : ℕ) (v : State I) (i : I) :
    let W := F.window entry u read
    W.A θ t v i = (∑ j, (F.W θ i j + ∑ a, u t a * F.B θ a i j) * v j) ∧
    W.B θ t = fderiv ℝ (fun p => F.drive (u t) (W.path θ t,p)) θ := by
  intro W
  have he : W.A θ t = matrix F (u t) θ := state_block F (u t) θ (W.path θ t) smooth
  exact ⟨by rw [he,matrix_apply],parameter_block F (u t) θ (W.path θ t) smooth⟩

end Physical

section Expansion
variable (W : Window P I M T) (θ : P)

def D (t : ℕ) := diagonal (W.drive t (W.path θ t,θ))

theorem zero : W.L θ 0 = 0 := rfl

theorem step (t : ℕ) (d : P) :
    W.L θ (t+1) d = D W θ t (W.A θ t (W.L θ t d) + W.B θ t d) := rfl

/-- All direct parameter actions use exactly the same perturbation d. -/
theorem three_steps (d : P) :
    let G := D W θ
    let S := W.A θ
    let B := W.B θ
    W.L θ 1 d = G 0 (B 0 d) ∧
    W.L θ 2 d = G 1 (S 1 (G 0 (B 0 d))) + G 1 (B 1 d) ∧
    W.L θ 3 d = G 2 (S 2 (G 1 (S 1 (G 0 (B 0 d))))) +
      G 2 (S 2 (G 1 (B 1 d))) + G 2 (B 2 d) := by
  intro G S B
  have h1 : W.L θ 1 d = G 0 (B 0 d) := by
    rw [step W θ 0,zero,ContinuousLinearMap.zero_apply,map_zero,zero_add]
  have h2 : W.L θ 2 d = G 1 (S 1 (G 0 (B 0 d))) + G 1 (B 1 d) := by
    rw [step W θ 1,h1,map_add]
  refine ⟨h1,h2,?_⟩
  rw [step W θ 2,h2,map_add,map_add,map_add]

end Expansion

section Stacking
variable [Fintype I]
variable (W : Window P I M T)

/-- In the one-step approximation the perturbation is a pair of state
and parameter deviations. Both blocks are evaluated at the same point. -/
theorem step_little_o (θ : P) (h : W.Branch θ) (t : ℕ) (ht : t < T) :
    (fun d : State I × P =>
      clipped (W.drive t (W.path θ t + d.1, θ + d.2)) - W.path θ (t+1) -
        D W θ t (W.A θ t d.1 + W.B θ t d.2)) =o[𝓝 0]
      (fun d : State I × P => ‖d‖) := by
  have db := split_blocks _ _ _ (h.driveDiff t ht).hasFDerivAt
  have dc := (clipped_derivative _ (h.regularity t ht)).comp
    (f := W.drive t) (W.path θ t,θ) db
  have err := hasFDerivAt_iff_isLittleO_nhds_zero.mp dc
  exact isLittleO_norm_right.mpr err

/-- The unrolled expression is the actual directional differential. -/
theorem third_derivative (θ : P) (h : W.Branch θ) (ht : 3 ≤ T) (d : P) :
    let G := D W θ
    let S := W.A θ
    let B := W.B θ
    fderiv ℝ (fun p => W.path p 3) θ d =
      G 2 (S 2 (G 1 (S 1 (G 0 (B 0 d))))) +
      G 2 (S 2 (G 1 (B 1 d))) + G 2 (B 2 d) := by
  intro G S B
  rw [(W.state_derivative θ h 3 ht).fderiv]
  exact (three_steps W θ d).2.2

def rollout (p : P) : Fin T → State I := fun t => W.path p (t.val+1)

def stacked (θ : P) : P →L[ℝ] (Fin T → State I) :=
  ContinuousLinearMap.pi (fun t => W.L θ (t.val+1))

theorem stack_derivative (θ : P) (h : W.Branch θ) :
    HasFDerivAt (rollout W) (stacked W θ) θ := by
  apply hasFDerivAt_pi'.mpr
  intro t
  exact W.state_derivative θ h (t.val+1) t.isLt

theorem little_o (θ : P) (h : W.Branch θ) :
    (fun d => rollout W (θ+d) - rollout W θ - stacked W θ d) =o[𝓝 0]
      (fun d : P => ‖d‖) :=
  isLittleO_norm_right.mpr
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp (stack_derivative W θ h))

/-- Without additional parameter-domain restrictions, the first-order
trajectory directions along differentiable parameter paths through θ are
exactly the image of the stacked response. -/
theorem tangent_iff (θ : P) (h : W.Branch θ) (z : Fin T → State I) :
    (∃ d, stacked W θ d = z) ↔
    ∃ c : ℝ → P, c 0 = θ ∧ DifferentiableAt ℝ c 0 ∧ HasDerivAt (rollout W ∘ c) z 0 := by
  constructor
  · rintro ⟨d,rfl⟩
    let c := fun t : ℝ => θ + t • d
    have start : c 0 = θ := by simp [c]
    have path : HasDerivAt c d 0 := by
      simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add θ
    refine ⟨c,start,path.differentiableAt,?_⟩
    have hd : HasFDerivAt (rollout W) (stacked W θ) (c 0) := start.symm ▸ stack_derivative W θ h
    exact hd.comp_hasDerivAt 0 path
  · rintro ⟨c,start,hc,hz⟩
    have hd : HasFDerivAt (rollout W) (stacked W θ) (c 0) := by rw [start];exact stack_derivative W θ h
    exact ⟨deriv c 0,(hd.comp_hasDerivAt 0 hc.hasDerivAt).unique hz⟩

end Stacking
end RC.ResponseDetail
