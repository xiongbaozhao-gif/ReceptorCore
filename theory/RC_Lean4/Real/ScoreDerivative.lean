import Gaussian
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! §3.2.7. Fréchet derivatives of the actual Gaussian groups of §2.2.
All trajectory increments include the effects of upstream states.
Directly trained readout coefficients are treated separately at the end. -/
set_option autoImplicit false
noncomputable section
namespace RC.ScoreDerivative
open RC.Weighted RC.Gaussian
open scoped RealInnerProductSpace

variable {E P I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S : E →ₗ[ℝ] E}
  [NormedAddCommGroup P] [NormedSpace ℝ P]

def pairing (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ

def gradient (s : SPD S) (μ z : E) : E →L[ℝ] ℝ :=
  (2 : ℝ) • pairing E (invert s (z-μ))

theorem gradient_apply (s : SPD S) (μ z d : E) :
    gradient s μ z d = 2 * ⟪invert s (z-μ),d⟫ := rfl

/-- The complete derivative as a continuous functional, without a diagonal or
isotropic scale restriction. -/
theorem square_derivative (s : SPD S) (μ z : E) :
    HasFDerivAt (square s μ) (gradient s μ z) z := by
  let A : E →L[ℝ] E := (invert s).toContinuousLinearEquiv.toContinuousLinearMap
  let D := ContinuousLinearMap.id ℝ E
  have sub : HasFDerivAt (fun x : E => x-μ) D z := (hasFDerivAt_id z).sub_const μ
  have deriv := ((pairing E).hasFDerivAt.comp z sub).clm_apply (A.hasFDerivAt.comp z sub)
  have eq : (pairing E (z-μ)).comp (A.comp D) +
      ((pairing E).comp D).flip (A (z-μ)) = gradient s μ z := by
    apply ContinuousLinearMap.ext
    intro d
    change ⟪z-μ,invert s d⟫ + ⟪d,invert s (z-μ)⟫ = gradient s μ z d
    have hs : ⟪invert s (z-μ),d⟫ = ⟪z-μ,invert s d⟫ :=
      (inverse_spd s).symm (z-μ) d
    rw [gradient_apply, ← hs,real_inner_comm (invert s (z-μ)) d,two_mul]
  rw [← eq]
  exact deriv

theorem square_fderiv (s : SPD S) (μ z d : E) :
    fderiv ℝ (square s μ) z d = 2 * ⟪invert s (z-μ),d⟫ := by
  rw [(square_derivative s μ z).fderiv,gradient_apply]

variable [Fintype I]

/-- Apply the same selection to the stacked trajectory derivative as to
the trajectory itself. A group may read arbitrary lags of arbitrary nodes. -/
def selection (g : RC.Gaussian.Group I) : (I → ℝ) →L[ℝ] Coordinates g.n :=
  (EuclideanSpace.equiv (Fin g.n) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j : Fin g.n => ContinuousLinearMap.proj (g.pick j)))


def row (g : RC.Gaussian.Group I) (Z : I → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  (gradient g.positive g.center (g.select Z)).comp (selection g)

theorem group_derivative (g : RC.Gaussian.Group I) (Z : I → ℝ) : HasFDerivAt g.q (row g Z) Z :=
  (square_derivative g.positive g.center (selection g Z)).comp Z (selection g).hasFDerivAt

variable {Z : P → I → ℝ} {L : P →L[ℝ] (I → ℝ)} {θ : P}

theorem along_trajectory (g : RC.Gaussian.Group I) (h : HasFDerivAt Z L θ) :
    HasFDerivAt (fun p => g.q (Z p)) ((row g (Z θ)).comp L) θ :=
  (group_derivative g (Z θ)).comp θ h

theorem trajectory_formula (g : RC.Gaussian.Group I) (h : HasFDerivAt Z L θ) (d : P) :
    fderiv ℝ (fun p => g.q (Z p)) θ d =
      2 * ⟪invert g.positive (g.select (Z θ)-g.center),g.select (L d)⟫ := by
  rw [(along_trajectory g h).fderiv]
  rfl

theorem distance_margin (g : RC.Gaussian.Group I) (u : ℝ) (h : HasFDerivAt Z L θ) :
    HasFDerivAt (fun p => g.threshold-u-g.q (Z p)) (-((row g (Z θ)).comp L)) θ :=
  (along_trajectory g h).const_sub _

theorem score_derivative (g : RC.Gaussian.Group I) (h : HasFDerivAt Z L θ) :
    HasFDerivAt (fun p => g.score (Z p)) ((-1/2 : ℝ) • (row g (Z θ)).comp L) θ := by
  have r := ((along_trajectory g h).const_mul (-1/2)).add_const g.bias
  have eq : (fun p => g.score (Z p)) =
      (fun p => (-1/2 : ℝ) * g.q (Z p) + g.bias) := by
    funext p
    unfold RC.Gaussian.Group.score
    ring
  rw [eq]
  exact r

theorem competition_margin (g k : RC.Gaussian.Group I) (v : ℝ) (h : HasFDerivAt Z L θ) :
    HasFDerivAt (fun p => g.score (Z p)-k.score (Z p)-v)
      ((-1/2 : ℝ) • (row g (Z θ)).comp L - (-1/2 : ℝ) • (row k (Z θ)).comp L) θ :=
  ((score_derivative g h).sub (score_derivative k h)).sub_const v

theorem silent_margin (g : RC.Gaussian.Group I) (u : ℝ) (h : HasFDerivAt Z L θ) :
    HasFDerivAt (fun p => g.q (Z p)-(g.threshold+u)) ((row g (Z θ)).comp L) θ :=
  (along_trajectory g h).sub_const _

section Learned

/-- When using the inverse scale as a trainable readout coordinate, its
derivative is an input to the product rule. Both copies of the selected
state also carry the negative derivative of the learned center. -/
def precision {S : E →ₗ[ℝ] E} (s : SPD S) : E →L[ℝ] E :=
  (invert s).toContinuousLinearEquiv.toContinuousLinearMap

variable {A : P → E →ₗ[ℝ] E} {z μ : P → E}
  {Z' M' : P →L[ℝ] E} {A' : P →L[ℝ] (E →L[ℝ] E)}
  {ρ κ : P → ℝ} {R' K' : P →L[ℝ] ℝ}

def jointRow (w : E) (B : E →L[ℝ] E) (D : P →L[ℝ] E)
    (B' : P →L[ℝ] (E →L[ℝ] E)) : P →L[ℝ] ℝ :=
  (pairing E w).comp (B.comp D + B'.flip w) + ((pairing E).comp D).flip (B w)

theorem joint_apply (s : SPD S) (w : E) (D : P →L[ℝ] E)
    (B' : P →L[ℝ] (E →L[ℝ] E)) (d : P) :
    jointRow w (precision s) D B' d =
      2 * ⟪invert s w,D d⟫ + ⟪w,B' d w⟫ := by
  change ⟪w,invert s (D d) + B' d w⟫ + ⟪D d,invert s w⟫ = _
  have hs : ⟪invert s w,D d⟫ = ⟪w,invert s (D d)⟫ := (inverse_spd s).symm w (D d)
  rw [inner_add_right, ← hs,real_inner_comm (invert s w) (D d)]
  ring

theorem joint_square (s : ∀ p, SPD (A p)) (hz : HasFDerivAt z Z' θ)
    (hm : HasFDerivAt μ M' θ)
    (ha : HasFDerivAt (fun p => precision (s p)) A' θ) :
    HasFDerivAt (fun p => square (s p) (μ p) (z p))
      (jointRow (z θ-μ θ) (precision (s θ)) (Z'-M') A') θ :=
  ((pairing E).hasFDerivAt.comp θ (hz.sub hm)).clm_apply (ha.clm_apply (hz.sub hm))

theorem joint_threshold (s : ∀ p, SPD (A p)) (u : ℝ)
    (hz : HasFDerivAt z Z' θ) (hm : HasFDerivAt μ M' θ)
    (ha : HasFDerivAt (fun p => precision (s p)) A' θ)
    (hr : HasFDerivAt ρ R' θ) :
    HasFDerivAt (fun p => ρ p-u-square (s p) (μ p) (z p))
      (R' - jointRow (z θ-μ θ) (precision (s θ)) (Z'-M') A') θ :=
  (hr.sub_const u).sub (joint_square s hz hm ha)

theorem joint_score (s : ∀ p, SPD (A p))
    (hz : HasFDerivAt z Z' θ) (hm : HasFDerivAt μ M' θ)
    (ha : HasFDerivAt (fun p => precision (s p)) A' θ)
    (hk : HasFDerivAt κ K' θ) :
    HasFDerivAt (fun p => (-1/2 : ℝ)*square (s p) (μ p) (z p)+κ p)
      ((-1/2 : ℝ) • jointRow (z θ-μ θ) (precision (s θ)) (Z'-M') A' + K') θ :=
  ((joint_square s hz hm ha).const_mul (-1/2)).add hk

end Learned

end RC.ScoreDerivative
end

