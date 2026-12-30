import Optimization
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
Sections 3.2.4, 3.2.6 and 4.2.2. All maps here are finite-dimensional
real operators, so that transpose means adjoint in orthonormal coordinates.
The form Q is arbitrary positive definite and symmetric. No full-rank
assumption is made on the time response L.
-/
set_option autoImplicit false
noncomputable section
namespace RC.Weighted
open scoped RealInnerProductSpace
open LinearMap

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

structure SPD (Q : E →ₗ[ℝ] E) : Prop where
  symm : ∀ x y, ⟪Q x,y⟫ = ⟪x,Q y⟫
  pos : ∀ x, x ≠ 0 → 0 < ⟪Q x,x⟫

theorem SPD.nonneg {Q : E →ₗ[ℝ] E} (q : SPD Q) (x : E) : 0 ≤ ⟪Q x,x⟫ := by
  by_cases hx : x = 0
  · simp [hx]
  exact (q.pos x hx).le

theorem SPD.eq_zero {Q : E →ₗ[ℝ] E} (q : SPD Q) {x : E} (h : ⟪Q x,x⟫ = 0) : x = 0 :=
  Classical.byContradiction fun ne => (q.pos x ne).ne' h

theorem SPD.inj {Q : E →ₗ[ℝ] E} (q : SPD Q) : Function.Injective Q := by
  intro x y h
  apply sub_eq_zero.mp
  apply q.eq_zero
  rw [map_sub,h,sub_self,inner_zero_left]

variable [FiniteDimensional ℝ E]

def riesz (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃ₗ[ℝ] Module.Dual ℝ E := by
  have inj : Function.Injective (innerₗ E) := by
    intro x y h
    exact ext_inner_right ℝ (fun z => LinearMap.congr_fun h z)
  exact LinearEquiv.ofBijective (innerₗ E)
    ⟨inj,(injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ E = Module.finrank ℝ (Module.Dual ℝ E) by
        rw [Subspace.dual_finrank_eq])).mp inj⟩

def transpose (L : E →ₗ[ℝ] F) : F →ₗ[ℝ] E :=
  (riesz E).symm.toLinearMap.comp ((innerₗ F).comp L).flip

theorem transpose_pair (L : E →ₗ[ℝ] F) (y : F) (x : E) :
    ⟪transpose L y,x⟫ = ⟪L x,y⟫ :=
  LinearMap.congr_fun ((riesz E).apply_symm_apply (((innerₗ F).comp L).flip y)) x

variable {Q : E →ₗ[ℝ] E} (q : SPD Q) (L : E →ₗ[ℝ] F)

def invert (q : SPD Q) : E ≃ₗ[ℝ] E :=
  (LinearEquiv.ofBijective Q ⟨q.inj, injective_iff_surjective.mp q.inj⟩).symm

theorem invert_spec (q : SPD Q) (x : E) : Q (invert q x) = x :=
  (invert q).symm_apply_apply x

/-- The Gram operator G = L Q⁻¹ Lᵀ. -/
def gram (q : SPD Q) (L : E →ₗ[ℝ] F) : F →ₗ[ℝ] F :=
  L.comp ((invert q).toLinearMap.comp (transpose L))

theorem gram_apply (q : SPD Q) (L : E →ₗ[ℝ] F) (z : F) :
    gram q L z = L (invert q (transpose L z)) := rfl

theorem gram_into (q : SPD Q) (L : E →ₗ[ℝ] F) (z : F) :
    gram q L z ∈ range L := ⟨_,rfl⟩

theorem gram_pos (q : SPD Q) (L : E →ₗ[ℝ] F) {z : F} (hz : z ∈ range L)
    (ne : z ≠ 0) : 0 < ⟪gram q L z,z⟫ := by
  rw [gram_apply, ← transpose_pair]
  have nn : invert q (transpose L z) ≠ 0 := by
    intro h
    have e : transpose L z = 0 := by rw [← invert_spec q (transpose L z),h,map_zero]
    obtain ⟨x,hx⟩ := hz
    have t := transpose_pair L z x
    rw [e,hx,inner_zero_left] at t
    exact ne ((inner_self_eq_zero (𝕜 := ℝ)).mp t.symm)
  have h := q.pos _ nn
  rwa [invert_spec] at h

def onRange (q : SPD Q) (L : E →ₗ[ℝ] F) : range L →ₗ[ℝ] range L :=
  (gram q L).restrict (fun z _ => gram_into q L z)

theorem onRange_inj (q : SPD Q) (L : E →ₗ[ℝ] F) : Function.Injective (onRange q L) := by
  intro x y e
  apply sub_eq_zero.mp
  by_contra ne
  have pos := gram_pos q L (x-y).property (fun h => ne (Subtype.ext h))
  have hz : gram q L (↑(x-y)) = 0 := by
    change ((onRange q L (x-y)) : F) = 0
    rw [map_sub,e,sub_self,Submodule.coe_zero]
  exact (lt_irrefl (0 : ℝ)) (by simpa only [hz,inner_zero_left] using pos)

def restrictedInverse (q : SPD Q) (L : E →ₗ[ℝ] F) : range L ≃ₗ[ℝ] range L :=
  (LinearEquiv.ofBijective (onRange q L)
    ⟨onRange_inj q L,injective_iff_surjective.mp (onRange_inj q L)⟩).symm

/-- First project onto the reachable space, then invert G there. -/
def pinv (q : SPD Q) (L : E →ₗ[ℝ] F) : F →ₗ[ℝ] F :=
  (range L).subtype.comp ((restrictedInverse q L).toLinearMap.comp
    (range L).orthogonalProjection.toLinearMap)

def project (L : E →ₗ[ℝ] F) (z : F) : F := (range L).orthogonalProjection z

theorem pinv_into (q : SPD Q) (L : E →ₗ[ℝ] F) (z : F) : pinv q L z ∈ range L :=
  (restrictedInverse q L ((range L).orthogonalProjection z)).property

theorem gram_pinv (q : SPD Q) (L : E →ₗ[ℝ] F) (z : F) :
    gram q L (pinv q L z) = project L z :=
  congrArg Subtype.val ((restrictedInverse q L).symm_apply_apply ((range L).orthogonalProjection z))

theorem project_reachable (L : E →ₗ[ℝ] F) {z : F} (hz : z ∈ range L) : project L z = z :=
  congrArg Subtype.val (Submodule.orthogonalProjection_mem_subspace_eq_self (⟨z,hz⟩ : range L))

theorem gram_project (q : SPD Q) (L : E →ₗ[ℝ] F) (z : F) :
    gram q L (project L z) = gram q L z := by
  have he : transpose L (project L z) = transpose L z := by
    apply ext_inner_right ℝ
    intro x
    rw [transpose_pair,transpose_pair]
    have h := Submodule.sub_orthogonalProjection_mem_orthogonal (K := range L) z
    have eq := ((range L).mem_orthogonal _).mp h (L x) ⟨x,rfl⟩
    rw [inner_sub_right] at eq
    exact (sub_eq_zero.mp eq).symm
  rw [gram_apply,gram_apply,he]

theorem pinv_gram (q : SPD Q) (L : E →ₗ[ℝ] F) (z : F) :
    pinv q L (gram q L z) = project L z := by
  have he : gram q L (pinv q L (gram q L z)) = gram q L (project L z) := by
    rw [gram_pinv,gram_project,project_reachable L (gram_into q L z)]
  exact congrArg Subtype.val (onRange_inj q L
    (a₁ := ⟨_,pinv_into q L (gram q L z)⟩) (a₂ := (range L).orthogonalProjection z) (Subtype.ext he))

/-- The four Moore–Penrose identities, without an invertibility premise. -/
theorem penrose (q : SPD Q) (L : E →ₗ[ℝ] F) :
    let G := gram q L
    let H := pinv q L
    (∀ z, G (H (G z)) = G z) ∧
    (∀ z, H (G (H z)) = H z) ∧
    (∀ x y, ⟪G (H x),y⟫ = ⟪x,G (H y)⟫) ∧
    (∀ x y, ⟪H (G x),y⟫ = ⟪x,H (G y)⟫) := by
  dsimp only
  refine ⟨fun z => ?_, fun z => ?_, fun x y => ?_, fun x y => ?_⟩
  · rw [gram_pinv,project_reachable L (gram_into q L z)]
  · rw [pinv_gram,project_reachable L (pinv_into q L z)]
  · rw [gram_pinv,gram_pinv]
    exact (range L).inner_orthogonalProjection_left_eq_right x y
  · rw [pinv_gram,pinv_gram]
    exact (range L).inner_orthogonalProjection_left_eq_right x y

/-- Weighted right inverse on the attainable trajectory space. -/
def step (q : SPD Q) (L : E →ₗ[ℝ] F) (z : F) : E :=
  invert q (transpose L (pinv q L z))

theorem step_stationary (q : SPD Q) (L : E →ₗ[ℝ] F) (z : F) :
    Q (step q L z) = transpose L (pinv q L z) :=
  invert_spec q _

theorem step_iff (q : SPD Q) (L : E →ₗ[ℝ] F) (z : F) :
    L (step q L z) = z ↔ z ∈ range L := by
  exact ⟨fun h => ⟨_,h⟩,fun h => (gram_pinv q L z).trans (project_reachable L h)⟩

theorem step_pair (q : SPD Q) (L : E →ₗ[ℝ] F) (z : F) (x : E) :
    ⟪Q (step q L z),x⟫ = ⟪L x,pinv q L z⟫ := by
  rw [step_stationary, transpose_pair]

theorem energy (q : SPD Q) (L : E →ₗ[ℝ] F) {z : F} (hz : z ∈ range L) :
    ⟪Q (step q L z),step q L z⟫ = ⟪z,pinv q L z⟫ := by
  rw [step_pair,(step_iff q L z).mpr hz]

/-- The residual energy identity gives both the minimum value and uniqueness. -/
theorem gap (q : SPD Q) (L : E →ₗ[ℝ] F) {z : F} {x : E} (h : L x = z) :
    ⟪Q x,x⟫ = ⟪z,pinv q L z⟫ + ⟪Q (x-step q L z),x-step q L z⟫ := by
  have hx : ⟪Q (step q L z),x⟫ = ⟪z,pinv q L z⟫ := by rw [step_pair,h]
  have hcross : ⟪Q x,step q L z⟫ = ⟪z,pinv q L z⟫ := by
    rw [q.symm,real_inner_comm, hx]
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,hcross,hx,energy q L ⟨x,h⟩]
  ring

theorem weighted_solution (q : SPD Q) (L : E →ₗ[ℝ] F) {z : F} (hz : z ∈ range L) :
    L (step q L z) = z ∧
    ⟪Q (step q L z),step q L z⟫ = ⟪z,pinv q L z⟫ ∧
    ∀ x, L x = z →
      ⟪z,pinv q L z⟫ ≤ ⟪Q x,x⟫ ∧ (⟪Q x,x⟫ = ⟪z,pinv q L z⟫ ↔ x = step q L z) := by
  refine ⟨(step_iff q L z).mpr hz, energy q L hz, fun x hx => ?_⟩
  rw [gap q L hx]
  refine ⟨le_add_of_nonneg_right (q.nonneg _), ?_⟩
  rw [add_eq_left]
  exact ⟨fun eq => sub_eq_zero.mp (q.eq_zero eq), fun e => by simp [e]⟩

theorem reachable_positive (q : SPD Q) (L : E →ₗ[ℝ] F) {z : F}
    (hz : z ∈ range L) (ne : z ≠ 0) : 0 < ⟪z,pinv q L z⟫ := by
  rw [← energy q L hz]
  apply q.pos
  intro e
  have h := (step_iff q L z).mpr hz
  rw [e,map_zero] at h
  exact ne h.symm

theorem geometry_symmetric (q : SPD Q) (L : E →ₗ[ℝ] F) {x y : F}
    (hx : x ∈ range L) (hy : y ∈ range L) : ⟪pinv q L x,y⟫ = ⟪x,pinv q L y⟫ := by
  have h := step_pair q L x (step q L y)
  rw [(step_iff q L y).mpr hy] at h
  rw [real_inner_comm, ← h,q.symm,real_inner_comm, step_pair,(step_iff q L x).mpr hx]

/-- The ambient pseudoinverse can give cost zero to a nonzero direction
orthogonal to the reachable space. The equality constraint excludes it. -/
theorem orthogonal_not_reachable (q : SPD Q) (L : E →ₗ[ℝ] F) {z : F}
    (hn : z ≠ 0) (hz : ∀ x, ⟪L x,z⟫ = 0) :
    ⟪z,pinv q L z⟫ = 0 ∧ ¬ ∃ x, L x = z := by
  obtain ⟨x,h⟩ := pinv_into q L z
  refine ⟨?_, ?_⟩
  · rw [real_inner_comm, ← h,hz]
  · rintro ⟨v,hv⟩
    have t := hz v
    rw [hv] at t
    exact hn (inner_self_eq_zero.mp t)

theorem equality_minimum (q : SPD Q) (L : E →ₗ[ℝ] F)
    (origin : E) (b : F) (feasible : ∃ x, L x = b) :
    let r := b - L origin
    let d := step q L r
    let f := fun x => ⟪Q (x-origin),x-origin⟫ / 2
    Optimization.Minimizes {x | L x = b} f (origin + d) ∧
      f (origin + d) = ⟪r,pinv q L r⟫ / 2 ∧
      ∀ x, Optimization.Minimizes {x | L x = b} f x → x = origin + d := by
  intro r d f
  have hr : r ∈ range L := by
    obtain ⟨x,hx⟩ := feasible
    exact ⟨x-origin,by rw [map_sub,hx]⟩
  obtain ⟨ok,en,character⟩ := weighted_solution q L hr
  have solution : L (origin+d) = b := by
    change L (origin+step q L r) = b
    rw [map_add,ok]
    dsimp only [r]
    rw [add_comm,sub_add_cancel]
  have value : f (origin+d) = ⟪r,pinv q L r⟫ / 2 := by
    dsimp only [f,d]
    rw [add_sub_cancel_left,en]
  have cmp (x : E) (hx : L x = b) := character (x-origin) (by rw [map_sub,hx])
  refine ⟨⟨solution,fun x hx => ?_⟩,value,fun x hx => ?_⟩
  · rw [value]
    exact div_le_div_of_nonneg_right (cmp _ hx).1 (by norm_num)
  · have lo := hx.2 (origin+d) solution
    rw [value] at lo
    dsimp only [f] at lo
    have e : x-origin = d := (cmp x hx.1).2.mp (le_antisymm (by linarith) (cmp x hx.1).1)
    exact (sub_eq_iff_eq_add'.mp e)

/-- The Q-induced inner product, without assuming a square-root oracle. -/
def quadraticCore (q : SPD Q) : InnerProductSpace.Core ℝ E where
  inner x y := ⟪Q x,y⟫
  conj_inner_symm x y := by
    change ⟪Q y,x⟫ = ⟪Q x,y⟫
    rw [q.symm y x, real_inner_comm]
  re_inner_nonneg x := q.nonneg x
  add_left x y z := by rw [map_add, inner_add_left]
  smul_left x y r := by
    change ⟪Q (r • x),y⟫ = r * ⟪Q x,y⟫
    rw [map_smul, real_inner_smul_left]
  definite _ h := q.eq_zero h

/-- Transport a positive form on a finite-dimensional vector space to
the Hilbert-space minimization theorem. The norm on V is local here. -/
theorem core_minimum {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : InnerProductSpace.Core ℝ V) (T : E ≃ₗ[ℝ] V) (c : E) (D : Set E)
    (hne : D.Nonempty) (hclosed : IsClosed D) (hcv : Convex ℝ D) :
    ∃! x, Optimization.Minimizes D
      (fun y => b.inner (T (y-c)) (T (y-c)) / 2) x := by
  letI : NormedAddCommGroup V := b.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore b
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have eq : (fun y => b.inner (T (y-c)) (T (y-c)) / 2) =
      Optimization.cost T.toContinuousLinearEquiv c := by
    funext y
    change ⟪T (y-c),T (y-c)⟫ / 2 = ‖T (y-c)‖^2 / 2
    rw [real_inner_self_eq_norm_sq]
  rw [eq]
  exact Optimization.projection_exists_unique T.toContinuousLinearEquiv c hne hclosed hcv

/-- Section 4.1.3 for a general SPD operator Q, including inequalities. -/
theorem closed_convex (q : SPD Q) (c : E) (D : Set E)
    (hne : D.Nonempty) (hclosed : IsClosed D) (hcv : Convex ℝ D) :
    ∃! x, Optimization.Minimizes D (fun y => ⟪Q (y-c),y-c⟫ / 2) x :=
  core_minimum (quadraticCore q) (LinearEquiv.refl ℝ E) c D hne hclosed hcv


end RC.Weighted
end
