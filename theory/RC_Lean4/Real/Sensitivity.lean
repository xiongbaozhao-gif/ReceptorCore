import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith

/-! Equation (3.2). The same parameter value is an input to every drive.
    Derivatives are Fréchet derivatives on a fixed input branch. -/
set_option autoImplicit false

noncomputable section
namespace RC.Sensitivity

open Set Filter
open scoped Topology

def clip (u : ℝ) : ℝ := max (-1) (min 1 u)

def slope (u : ℝ) : ℝ →L[ℝ] ℝ :=
  if -1 < u ∧ u < 1 then ContinuousLinearMap.id ℝ ℝ else 0

theorem scalar_derivative (u : ℝ) (lo : u ≠ -1) (hi : u ≠ 1) :
    HasFDerivAt clip (slope u) u := by
  rcases lt_or_gt_of_ne lo with hl | hl
  · rw [slope, if_neg (by intro h; linarith [h.1] : ¬ (-1 < u ∧ u < 1))]
    apply (hasFDerivAt_const (𝕜 := ℝ) (-1 : ℝ) u).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hl] with x hx
    exact max_eq_left (le_trans (min_le_right 1 x) hx.le)
  rcases lt_or_gt_of_ne hi with hr | hr
  · rw [slope, if_pos ⟨hl, hr⟩]
    apply (hasFDerivAt_id (𝕜 := ℝ) u).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hl, eventually_lt_nhds hr] with x hx hy
    exact (congrArg (max (-1)) (min_eq_right hy.le)).trans (max_eq_right hx.le)
  · rw [slope, if_neg (by intro h; linarith [h.2] : ¬ (-1 < u ∧ u < 1))]
    apply (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) u).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hr] with x hx
    exact (congrArg (max (-1)) (min_eq_left hx.le)).trans (max_eq_right (by norm_num))

/-- At the two thresholds the scalar clip does not possess a two-sided derivative.
    This does not rule out differentiability of a particular composite function. -/
theorem kink (u : ℝ) (hk : u = -1 ∨ u = 1) : ¬ DifferentiableAt ℝ clip u := by
  intro h
  have inside : u ∈ Icc (-1 : ℝ) 1 := by rcases hk with rfl | rfl <;> norm_num
  have e : EqOn clip id (Icc (-1 : ℝ) 1) := by
    intro x hx
    exact (congrArg (max (-1)) (min_eq_right hx.2)).trans (max_eq_right hx.1)
  have hin : fderiv ℝ clip u = ContinuousLinearMap.id ℝ ℝ :=
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)).eq inside
      h.hasFDerivAt.hasFDerivWithinAt
      ((hasFDerivAt_id (𝕜 := ℝ) u).hasFDerivWithinAt.congr' e inside)
  have hout : fderiv ℝ clip u = 0 := by
    rcases hk with rfl | rfl
    · have mem : (-1 : ℝ) ∈ Icc (-2 : ℝ) (-1) := by norm_num
      have eq : EqOn clip (fun _ => (-1 : ℝ)) (Icc (-2 : ℝ) (-1)) :=
        fun x hx => max_eq_left (le_trans (min_le_right 1 x) hx.2)
      exact (uniqueDiffOn_Icc (by norm_num : (-2 : ℝ) < -1)).eq mem
        h.hasFDerivAt.hasFDerivWithinAt
        ((hasFDerivAt_const (𝕜 := ℝ) (-1 : ℝ) (-1 : ℝ)).hasFDerivWithinAt.congr' eq mem)
    · have mem : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := by norm_num
      have eq : EqOn clip (fun _ => (1 : ℝ)) (Icc (1 : ℝ) 2) := by
        intro x hx
        exact (congrArg (max (-1)) (min_eq_left hx.1)).trans (max_eq_right (by norm_num))
      exact (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2)).eq mem
        h.hasFDerivAt.hasFDerivWithinAt
        ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (1 : ℝ)).hasFDerivWithinAt.congr' eq mem)
  have contradiction := congrArg (fun d : ℝ →L[ℝ] ℝ => d 1) (hin.symm.trans hout)
  simp at contradiction

variable {P X Y : Type}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A and B are the two blocks of a joint derivative. This lemma avoids the
    stronger and generally false claim that partial differentiability suffices. -/
theorem split_blocks (b : X × P → Y) (z : X × P) (J : X × P →L[ℝ] Y)
    (hb : HasFDerivAt b J z) :
    HasFDerivAt b ((J.comp (ContinuousLinearMap.inl ℝ X P)).coprod
                     (J.comp (ContinuousLinearMap.inr ℝ X P))) z := by
  apply hb.congr_fderiv
  apply ContinuousLinearMap.ext
  intro p
  rcases p with ⟨x, θ⟩
  simp [← map_add]

/-- The direct parameter block remains in addition to the state-mediated term. -/
theorem shared_chain (θ : P) (H : P → X) (L : P →L[ℝ] X)
    (b : X × P → Y) (A : X →L[ℝ] Y) (B : P →L[ℝ] Y)
    (hH : HasFDerivAt H L θ) (hb : HasFDerivAt b (A.coprod B) (H θ, θ)) :
    HasFDerivAt (fun p => b (H p, p)) (A.comp L + B) θ := by
  have h := hb.comp (f := fun p => (H p, p)) θ (hH.prodMk (hasFDerivAt_id (𝕜 := ℝ) θ))
  exact h.congr_fderiv (ContinuousLinearMap.ext (fun _ => rfl))

variable {ι : Type} [Fintype ι]
abbrev State (ι : Type) := ι → ℝ

def regular (z : State ι) : Prop := ∀ i, z i ≠ -1 ∧ z i ≠ 1

def clipped (z : State ι) : State ι := fun i => clip (z i)

def diagonal (z : State ι) : State ι →L[ℝ] State ι :=
  ContinuousLinearMap.pi (fun i => (slope (z i)).comp (ContinuousLinearMap.proj i))

omit [Fintype ι] in
theorem diagonal_apply (z v : State ι) (i : ι) :
    diagonal z v i = if -1 < z i ∧ z i < 1 then v i else 0 := by
  change slope (z i) (v i) = _
  unfold slope
  split <;> rfl

theorem clipped_derivative (z : State ι) (hz : regular z) :
    HasFDerivAt clipped (diagonal z) z := by
  apply hasFDerivAt_pi'.mpr
  intro i
  let p : State ι →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact (scalar_derivative (p z) (hz i).1 (hz i).2).comp z p.hasFDerivAt

theorem step_derivative (θ : P) (H : P → State ι) (L : P →L[ℝ] State ι)
    (b : State ι × P → State ι) (A : State ι →L[ℝ] State ι) (B : P →L[ℝ] State ι)
    (hH : HasFDerivAt H L θ) (hb : HasFDerivAt b (A.coprod B) (H θ, θ))
    (hz : regular (b (H θ, θ))) :
    HasFDerivAt (fun p => clipped (b (H p, p)))
      ((diagonal (b (H θ, θ))).comp (A.comp L + B)) θ :=
  (clipped_derivative (b (H θ, θ)) hz).comp (f := fun p => b (H p, p)) θ (shared_chain θ H L b A B hH hb)

def state (initial : P → State ι) (b : ℕ → State ι × P → State ι) : ℕ → P → State ι
  | 0 => initial
  | t + 1 => fun p => clipped (b t (state initial b t p, p))

def response (D A : ℕ → State ι →L[ℝ] State ι) (B : ℕ → P →L[ℝ] State ι)
    (L₀ : P →L[ℝ] State ι) : ℕ → P →L[ℝ] State ι
  | 0 => L₀
  | t + 1 => (D t).comp ((A t).comp (response D A B L₀ t) + B t)

def masks (θ : P) (initial : P → State ι) (b : ℕ → State ι × P → State ι)
    (t : ℕ) := diagonal (b t (state initial b t θ, θ))

theorem fixed_initial (θ : P) (s : State ι) :
    HasFDerivAt (fun _ : P => s) (0 : P →L[ℝ] State ι) θ :=
  hasFDerivAt_const s θ

/-- All time copies receive the same parameter. The entry sensitivity can be
    an inherited nonzero derivative or zero for a fixed entry state. -/
theorem sensitivity (θ : P) (T : ℕ) (initial : P → State ι)
    (b : ℕ → State ι × P → State ι) (A : ℕ → State ι →L[ℝ] State ι)
    (B : ℕ → P →L[ℝ] State ι) (L₀ : P →L[ℝ] State ι)
    (h0 : HasFDerivAt initial L₀ θ)
    (hb : ∀ t < T, HasFDerivAt (b t) ((A t).coprod (B t)) (state initial b t θ, θ))
    (hz : ∀ t < T, regular (b t (state initial b t θ, θ))) :
    ∀ t ≤ T, HasFDerivAt (state initial b t)
      (response (masks θ initial b) A B L₀ t) θ := by
  intro t
  induction t with
  | zero => exact fun _ => h0
  | succ t ih =>
    intro ht
    exact step_derivative θ _ _ (b t) (A t) (B t) (ih (by omega)) (hb t ht) (hz t ht)

/-- Differentiate a final vector-valued readout of the entire trajectory
    together with its direct dependence on the same parameter. -/
theorem full_jacobian (θ : P) (T : ℕ) (initial : P → State ι)
    (b : ℕ → State ι × P → State ι) (A : ℕ → State ι →L[ℝ] State ι)
    (B : ℕ → P →L[ℝ] State ι) (L₀ : P →L[ℝ] State ι)
    (h0 : HasFDerivAt initial L₀ θ)
    (hb : ∀ t < T, HasFDerivAt (b t) ((A t).coprod (B t)) (state initial b t θ, θ))
    (hz : ∀ t < T, regular (b t (state initial b t θ, θ)))
    (readout : (Fin (T+1) → State ι) × P → Y)
    (C : (Fin (T+1) → State ι) →L[ℝ] Y) (R : P →L[ℝ] Y)
    (hr : HasFDerivAt readout (C.coprod R)
      ((fun t : Fin (T+1) => state initial b t.val θ), θ)) :
    HasFDerivAt (fun p => readout ((fun t : Fin (T+1) => state initial b t.val p), p))
      (C.comp (ContinuousLinearMap.pi
        (fun t : Fin (T+1) => response (masks θ initial b) A B L₀ t.val)) + R) θ := by
  have ht : HasFDerivAt (fun p t => state initial b t.val p)
      (ContinuousLinearMap.pi
        (fun t : Fin (T+1) => response (masks θ initial b) A B L₀ t.val)) θ := by
    apply hasFDerivAt_pi'.mpr
    intro t
    exact sensitivity θ T initial b A B L₀ h0 hb hz t.val (by omega)
  exact shared_chain θ _ _ readout C R ht hr

end RC.Sensitivity
