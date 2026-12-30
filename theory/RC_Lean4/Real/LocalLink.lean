import Sensitivity
import Convergence
import Separation
import Trajectory

/-! Link (3.2), (3.3) and (4.1) on the same finite rollout.
The parameter space is real Hilbert for minimization; constraint vectors have
the Euclidean norm. Finite state histories use their product topology.
Coordinate extraction is used only for inequalities and dual pairing. -/
set_option autoImplicit false
noncomputable section
namespace RC.LocalLink

open Set Metric Filter RC.Sensitivity RC.Convergence
open scoped Topology

abbrev History (I : Type) (T : ℕ) := Fin (T+1) → State I

/-- One fixed entrance and input branch. The readout may depend directly on the
parameter in addition to all the states, including the entrance. -/
structure Window (P I M : Type) (T : ℕ) where
  entry : State I
  drive : ℕ → State I × P → State I
  read : History I T × P → Scores M

namespace Window

variable {P I M : Type} {T : ℕ} (W : Window P I M T)

def path (θ : P) (t : ℕ) := state (fun _ => W.entry) W.drive t θ

def history (θ : P) : History I T := fun t => W.path θ t.val

def score (θ : P) := W.read (W.history θ, θ)

/-- An actual feasible trajectory in the clip convention of (2.1).
Only the first T updates are required. -/
def Realized (θ : P) : Prop :=
  ∃ x : ℕ → State I, x 0 = W.entry ∧
    (∀ t < T, ∀ i, x (t+1) i = Trajectory.clip (W.drive t (x t, θ) i)) ∧
    ∀ i, 0 ≤ W.read ((fun t => x t.val), θ) i

theorem path_step (θ : P) (t : ℕ) (i : I) :
    W.path θ (t+1) i = Trajectory.clip (W.drive t (W.path θ t, θ) i) := by
  change clip _ = _
  rw [clip, Trajectory.clip, max_min_distrib_left, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
  rfl

theorem realized_iff (θ : P) : W.Realized θ ↔ ∀ i, 0 ≤ W.score θ i := by
  constructor
  · rintro ⟨x,h0,hu,hg⟩
    have eq : ∀ t ≤ T, x t = W.path θ t := by
      intro t
      induction t with
      | zero => exact fun _ => h0
      | succ t ih =>
        intro ht
        funext i
        rw [hu t ht, ih (by omega), W.path_step]
    have hh : (fun t : Fin (T+1) => x t.val) = W.history θ :=
      funext fun t => eq t.val (by omega)
    rw [hh] at hg
    exact hg
  · exact fun h => ⟨W.path θ, rfl, fun t _ => W.path_step θ t, h⟩

/-- Cutting a continuous rollout at a task boundary leaves every
subsequent state unchanged when its true entrance is transmitted. -/
theorem continue_state (p : P) (offset t : ℕ) :
    state (fun q => W.path q offset) (fun k => W.drive (offset+k)) t p =
      W.path p (offset+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [state,ih,Nat.add_succ]
    rfl

variable [NormedAddCommGroup P] [InnerProductSpace ℝ P] [Fintype I] [Fintype M]

/-- Joint differentiability is required only at reached pairs, with the
unclipped values avoiding the two scalar kinks for every active update. -/
structure Branch (θ : P) : Prop where
  driveDiff : ∀ t < T, DifferentiableAt ℝ (W.drive t) (W.path θ t, θ)
  regularity : ∀ t < T, regular (W.drive t (W.path θ t, θ))
  readDiff : DifferentiableAt ℝ W.read (W.history θ, θ)

def joint (θ : P) (t : ℕ) := fderiv ℝ (W.drive t) (W.path θ t, θ)

def A (θ : P) (t : ℕ) := (W.joint θ t).comp (ContinuousLinearMap.inl ℝ (State I) P)

def B (θ : P) (t : ℕ) := (W.joint θ t).comp (ContinuousLinearMap.inr ℝ (State I) P)

def L (θ : P) := response (masks θ (fun _ => W.entry) W.drive) (W.A θ) (W.B θ) 0

def readJoint (θ : P) := fderiv ℝ W.read (W.history θ, θ)

def C (θ : P) := (W.readJoint θ).comp (ContinuousLinearMap.inl ℝ (History I T) P)

def direct (θ : P) := (W.readJoint θ).comp (ContinuousLinearMap.inr ℝ (History I T) P)

/-- The computed Jacobian, with all time copies using the same parameter. -/
def jac (θ : P) : P →L[ℝ] Scores M :=
  (W.C θ).comp (ContinuousLinearMap.pi (fun t : Fin (T+1) => W.L θ t.val)) + W.direct θ

omit [Fintype I] [Fintype M] in
theorem response_step (θ : P) (t : ℕ) :
    W.L θ (t+1) = (diagonal (W.drive t (W.path θ t, θ))).comp
      ((W.A θ t).comp (W.L θ t) + W.B θ t) := rfl

omit [Fintype M] in
theorem state_derivative (θ : P) (h : W.Branch θ) (t : ℕ) (ht : t ≤ T) :
    HasFDerivAt (fun p => W.path p t) (W.L θ t) θ :=
  sensitivity θ T (fun _ => W.entry) W.drive (W.A θ) (W.B θ) 0 (fixed_initial θ W.entry)
    (fun k hk => split_blocks _ _ _ (h.driveDiff k hk).hasFDerivAt) h.regularity t ht

omit [Fintype I] [Fintype M] in
/-- At a cut of the *same* rollout the sensitivity of the next entry is
the previous terminal sensitivity. Resetting it to zero is not required. -/
theorem continue_response (θ : P) (offset t : ℕ) :
    response (masks θ (fun p => W.path p offset) (fun k => W.drive (offset+k)))
      (fun k => W.A θ (offset+k)) (fun k => W.B θ (offset+k)) (W.L θ offset) t =
      W.L θ (offset+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [response,ih,Nat.add_succ,W.response_step]
    unfold masks
    rw [W.continue_state]

omit [Fintype M] in
theorem continue_derivative (θ : P) (h : W.Branch θ) (offset t : ℕ)
    (ht : offset+t ≤ T) :
    HasFDerivAt (state (fun p => W.path p offset) (fun k => W.drive (offset+k)) t)
      (response (masks θ (fun p => W.path p offset) (fun k => W.drive (offset+k)))
        (fun k => W.A θ (offset+k)) (fun k => W.B θ (offset+k)) (W.L θ offset) t) θ := by
  have he : state (fun p => W.path p offset) (fun k => W.drive (offset+k)) t =
      fun p => W.path p (offset+t) := funext (fun p => W.continue_state p offset t)
  rw [he,W.continue_response]
  exact W.state_derivative θ h _ ht

theorem derivative (θ : P) (h : W.Branch θ) : HasFDerivAt W.score (W.jac θ) θ :=
  full_jacobian θ T (fun _ => W.entry) W.drive (W.A θ) (W.B θ) 0 (fixed_initial θ W.entry)
    (fun t ht => split_blocks _ _ _ (h.driveDiff t ht).hasFDerivAt) h.regularity
    W.read (W.C θ) (W.direct θ) (split_blocks _ _ _ h.readDiff.hasFDerivAt)

theorem computed_jacobian (θ : P) (h : W.Branch θ) :
    fderiv ℝ W.score θ = W.jac θ := (W.derivative θ h).fderiv

/-- No separate hypothesis about the derivative of the composed score. -/
structure Region (θ₀ : P) (R K κ : ℝ) : Prop where
  Lpos : 0 ≤ K
  kpos : 0 ≤ κ
  branch : ∀ θ ∈ closedBall θ₀ R, W.Branch θ
  lipschitz : ∀ x ∈ closedBall θ₀ R, ∀ z ∈ closedBall θ₀ R,
    ‖W.jac x - W.jac z‖ ≤ K * ‖x - z‖
  correctable : ∀ x ∈ closedBall θ₀ R,
    ∃ d ∈ admissible (W.score x) (W.jac x), ‖d‖ ≤ κ * violation (W.score x)
  small : (K * κ^2 / 2) * violation (W.score θ₀) ≤ 1/2
  room : 2 * κ * violation (W.score θ₀) < R

variable {θ₀ : P} {R K κ : ℝ}

theorem localData (h : W.Region θ₀ R K κ) : LocalData W.score W.jac θ₀ R K κ :=
  ⟨h.Lpos,h.kpos,fun x hx => W.derivative x (h.branch x hx),h.lipschitz,
   h.correctable,h.small,h.room⟩

omit [Fintype I] in
theorem unique_step [CompleteSpace P] (h : W.Region θ₀ R K κ)
    (x : P) (hx : x ∈ closedBall θ₀ R) :
    ∃! d, minimum (W.score x) (W.jac x) d := by
  obtain ⟨d,hd,_⟩ := h.correctable x hx
  exact minimum_exists _ _ ⟨d,hd⟩

/-- (3.3) uses the whole Hilbert space for the linearized minimum.
The strict interior bounds follow from the iteration, not a step constraint. -/
theorem rollout_convergence [CompleteSpace P] (h : W.Region θ₀ R K κ)
    {legal : Set P} (domain : closedBall θ₀ R ⊆ legal) :
    ∃ X : ℕ → P, X 0 = θ₀ ∧
      (∀ n, minimum (W.score (X n)) (W.jac (X n)) (X (n+1) - X n)) ∧
      Conclusion W.score θ₀ R K κ X ∧
      (∀ n, X n ∈ legal ∧ fderiv ℝ W.score (X n) = W.jac (X n)) ∧
      ∃ z ∈ legal, Tendsto X atTop (𝓝 z) ∧ dist z θ₀ < R ∧ W.Realized z := by
  obtain ⟨X,h0,hmin,hc⟩ := minimum_iteration (W.localData h)
  obtain ⟨z,hz,_,hb,hf,_⟩ := hc.limit
  refine ⟨X,h0,hmin,hc,?_,z,domain (mem_closedBall.mpr hb.le),hz,hb,
    (W.realized_iff z).mpr hf⟩
  intro n
  have hin := mem_closedBall.mpr (hc.inside n).le
  exact ⟨domain hin,W.computed_jacobian _ (h.branch _ hin)⟩

/-- Coordinate conversion from the Euclidean score to the finite product
used in separation. No equality of the two operator norms is needed. -/
def rows (θ : P) : M → ℝ := fun i => W.score θ i

def rowJac (θ : P) : P →L[ℝ] (M → ℝ) :=
  (ContinuousLinearMap.pi (fun i : M => EuclideanSpace.proj i)).comp (W.jac θ)

theorem row_derivative (θ : P) (h : W.Branch θ) :
    HasFDerivAt W.rows (W.rowJac θ) θ := by
  let π : Scores M →L[ℝ] (M → ℝ) := ContinuousLinearMap.pi (fun i => EuclideanSpace.proj i)
  exact π.hasFDerivAt.comp θ (W.derivative θ h)

variable {D : Set P}

omit [Fintype I] in
theorem conservative_iff [Nonempty M] (hD : IsCompact D) (hc : Convex ℝ D)
    (h0 : 0 ∈ D) (θ : P) (e : M → ℝ) :
    Separation.maximumGap D (W.rowJac θ) (-W.rows θ + e) ≤ 0 ↔
    ∃ d ∈ D, ∀ i, 0 ≤ W.score θ i + W.jac θ d i - e i :=
  Separation.equation_4_1 hD hc h0 (W.rowJac θ) W.rows θ e

omit [Fintype I] in
/-- A certified remainder suffices for the conservative update, even if
the segment leaves the current smooth piece. -/
theorem conservative_rollout [Nonempty M] (hD : IsCompact D) (hc : Convex ℝ D)
    (h0 : 0 ∈ D) (θ : P) (e : M → ℝ)
    (rem : ∀ d ∈ D, ∀ i, |W.score (θ+d) i - W.score θ i - W.jac θ d i| ≤ e i)
    (test : Separation.maximumGap D (W.rowJac θ) (-W.rows θ + e) ≤ 0) :
    ∃ d ∈ D, (∀ i, 0 ≤ W.score θ i + W.jac θ d i - e i) ∧ W.Realized (θ+d) := by
  obtain ⟨d,hd,hl,hf⟩ :=
    Separation.true_feasible hD hc h0 (W.rowJac θ) W.rows θ e rem test
  exact ⟨d,hd,hl,(W.realized_iff _).mpr hf⟩

/-- The Euclidean Taylor estimate dominates each coordinate separately.
This derivation does not use the small-error or correctability assumptions. -/
theorem row_remainder {B : Set P} (hc : Convex ℝ B)
    (branch : ∀ x ∈ B, W.Branch x)
    (lip : ∀ x ∈ B, ∀ z ∈ B, ‖W.jac x - W.jac z‖ ≤ K * ‖x - z‖)
    (θ d : P) (hx : θ ∈ B) (hy : θ+d ∈ B) (i : M) :
    |W.score (θ+d) i - W.score θ i - W.jac θ d i| ≤ K * ‖d‖ ^ 2 / 2 := by
  have bound := quadratic_remainder W.score W.jac B hc K
    (fun x h => W.derivative x (branch x h)) lip θ d hx hy
  have hi := (PiLp.norm_apply_le _ i).trans bound
  rwa [PiLp.sub_apply, PiLp.add_apply, Real.norm_eq_abs, ← sub_sub] at hi

theorem smooth_conservative_rollout [Nonempty M] (hD : IsCompact D) (hc : Convex ℝ D)
    (h0 : 0 ∈ D) (θ : P) (e : M → ℝ)
    {U : Set P} (hu : Convex ℝ U) (within : ∀ d ∈ D, θ + d ∈ U)
    (branch : ∀ x ∈ U, W.Branch x)
    (lip : ∀ x ∈ U, ∀ z ∈ U, ‖W.jac x - W.jac z‖ ≤ K * ‖x - z‖)
    (bound : ∀ d ∈ D, ∀ i, K * ‖d‖ ^ 2 / 2 ≤ e i)
    (test : Separation.maximumGap D (W.rowJac θ) (-W.rows θ + e) ≤ 0) :
    ∃ d ∈ D, (∀ i, 0 ≤ W.score θ i + W.jac θ d i - e i) ∧ W.Realized (θ+d) := by
  have hx : θ ∈ U := by simpa using within 0 h0
  exact W.conservative_rollout hD hc h0 θ e
    (fun d hd i => (W.row_remainder hu branch lip θ d hx (within d hd) i).trans
      (bound d hd i)) test

end Window

/-- Physical parameterization of the recurrent matrix, additive reception
and multiplicative reception in (2.2). Entries may share coordinates. -/
structure Weights (P I A : Type) where
  W : P → I → I → ℝ
  E : P → I → A → ℝ
  B : P → A → I → I → ℝ

namespace Weights
variable {P I A M : Type} {T : ℕ} (F : Weights P I A)
variable [Fintype I] [Fintype A]

def drive (u : A → ℝ) (z : State I × P) : State I :=
  Trajectory.drive (F.W z.2) (F.E z.2) (F.B z.2) u z.1

def window (entry : State I) (u : ℕ → A → ℝ) (read : History I T × P → Scores M) :
    Window P I M T := ⟨entry,fun t => F.drive (u t),read⟩

variable [NormedAddCommGroup P] [InnerProductSpace ℝ P]

structure SmoothAt (θ : P) : Prop where
  w : ∀ i j, DifferentiableAt ℝ (fun p => F.W p i j) θ
  e : ∀ i a, DifferentiableAt ℝ (fun p => F.E p i a) θ
  b : ∀ a i j, DifferentiableAt ℝ (fun p => F.B p a i j) θ

/-- The h-dependent receiving matrix is differentiated, rather than
held fixed when upstream states vary. -/
theorem joint_differentiable (θ : P) (h : F.SmoothAt θ) (u : A → ℝ) (s : State I) :
    DifferentiableAt ℝ (F.drive u) (s, θ) := by
  have fst (j : I) : DifferentiableAt ℝ (fun z : State I × P => z.1 j) (s, θ) :=
    (differentiableAt_apply (𝕜 := ℝ) (F' := fun _ : I => ℝ) j s).comp
      (f := fun z : State I × P => z.1) (s, θ) differentiableAt_fst
  have snd (f : P → ℝ) (hf : DifferentiableAt ℝ f θ) :
      DifferentiableAt ℝ (fun z : State I × P => f z.2) (s, θ) :=
    hf.comp (s, θ) differentiableAt_snd
  apply differentiableAt_pi.mpr
  intro i
  unfold drive Trajectory.drive Trajectory.mv Trajectory.receive Trajectory.mv
  apply DifferentiableAt.add
  · apply DifferentiableAt.sum
    intro j _
    exact (snd _ (h.w i j)).mul (fst j)
  · apply DifferentiableAt.sum
    intro a _
    apply DifferentiableAt.mul _ (differentiableAt_const _)
    apply DifferentiableAt.add (snd _ (h.e i a))
    apply DifferentiableAt.sum
    intro j _
    exact (snd _ (h.b a i j)).mul (fst j)

variable [Fintype M]

omit [Fintype M] in
/-- Apply this pointwise on a region to discharge the rollout hypotheses
for the concrete physical drive, including all modulation terms. -/
theorem branch (entry : State I) (u : ℕ → A → ℝ) (read : History I T × P → Scores M)
    (θ : P) (h : F.SmoothAt θ)
    (hk : ∀ t < T, regular (Trajectory.drive (F.W θ) (F.E θ) (F.B θ) (u t)
      ((F.window entry u read).path θ t)))
    (hr : DifferentiableAt ℝ read ((F.window entry u read).history θ, θ)) :
    (F.window entry u read).Branch θ :=
  ⟨fun t _ => F.joint_differentiable θ h (u t) _,hk,hr⟩

end Weights
end RC.LocalLink
