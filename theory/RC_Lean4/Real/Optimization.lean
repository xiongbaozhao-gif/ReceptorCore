import Trajectory
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Minimum perturbation after (3.1). A positive metric is represented by
    an invertible continuous linear map T into a real Hilbert space, so the
    squared metric is ‖T d‖². Neither feasibility nor pointwise uniqueness
    of the unoptimized trajectory equations is presumed. -/
set_option autoImplicit false
noncomputable section
namespace RC.Optimization
open Set
variable {E H I J R : Type}

def Minimizes (D : Set E) (f : E → ℝ) (x : E) : Prop :=
  x ∈ D ∧ ∀ y ∈ D, f x ≤ f y

section Projection
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def cost (T : E ≃L[ℝ] H) (center x : E) : ℝ := ‖T (x - center)‖ ^ 2 / 2

theorem positive_definite (T : E ≃L[ℝ] H) (center x : E) :
    0 < cost T center x ↔ x ≠ center := by
  constructor
  · rintro h rfl
    simp [cost] at h
  · intro h
    have hn : T (x - center) ≠ 0 := by
      intro e
      exact h (sub_eq_zero.mp (T.injective (e.trans (map_zero T).symm)))
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)) (by norm_num)

/-- Strictness from the parallelogram law applied to the transformed
    displacements. Only convexity is needed for uniqueness. -/
theorem projection_unique (T : E ≃L[ℝ] H) (center : E) {D : Set E}
    (hcv : Convex ℝ D) {x y : E}
    (hx : Minimizes D (cost T center) x) (hy : Minimizes D (cost T center) y) :
    x = y := by
  have ha : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  have hm : (1/2 : ℝ) • (x+y) ∈ D := by
    rw [smul_add]
    exact hcv hx.1 hy.1 (by norm_num) (by norm_num) ha
  have hc : center = (1/2 : ℝ) • center + (1/2 : ℝ) • center := by
    rw [← add_smul, ha, one_smul]
  have he : (1/2 : ℝ) • (x+y) - center =
      (1/2 : ℝ) • ((x-center)+(y-center)) := by
    calc
      _ = (1/2 : ℝ) • (x+y) - ((1/2 : ℝ) • center + (1/2 : ℝ) • center) :=
        congrArg (fun z => (1/2 : ℝ) • (x+y) - z) hc
      _ = _ := by rw [smul_add,smul_add,smul_sub,smul_sub,sub_add_sub_comm]
  have h₁ := hx.2 _ hm
  have h₂ := hy.2 _ hm
  unfold cost at h₁ h₂
  rw [he, map_smul, map_add, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1/2)] at h₁ h₂
  have h₃ := parallelogram_law_with_norm ℝ (T (x-center)) (T (y-center))
  have hz : ‖T (x-center) - T (y-center)‖ = 0 := by nlinarith
  exact sub_left_inj.mp (T.injective (sub_eq_zero.mp (norm_eq_zero.mp hz)))

/-- Transport the closed convex domain by T, project in the target
    Hilbert space, and pull the optimum back to the original parameters. -/
theorem projection_exists_unique [CompleteSpace H] (T : E ≃L[ℝ] H) (center : E)
    {D : Set E} (hne : D.Nonempty) (hclosed : IsClosed D) (hcv : Convex ℝ D) :
    ∃! x, Minimizes D (cost T center) x := by
  have closed : IsClosed (T '' D) := T.toHomeomorph.isClosedMap D hclosed
  have convex : Convex ℝ (T '' D) := hcv.linear_image T.toLinearEquiv.toLinearMap
  obtain ⟨v,hv,he⟩ := exists_norm_eq_iInf_of_complete_convex
    (hne.image T) closed.isComplete convex (T center)
  obtain ⟨x,hx,rfl⟩ := hv
  have hmin : Minimizes D (cost T center) x := by
    refine ⟨hx,?_⟩
    intro y hy
    have h : ‖T center - T x‖ ≤ ‖T center - T y‖ := by
      rw [he]
      exact ciInf_le (f := fun z : T '' D => ‖T center - (z : H)‖)
        ⟨0, Set.forall_mem_range.mpr (fun _ => norm_nonneg _)⟩
        ⟨T y, Set.mem_image_of_mem T hy⟩
    unfold cost
    rw [map_sub,map_sub,norm_sub_rev (T x),norm_sub_rev (T y)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (by norm_num)
  exact ⟨x,hmin,fun _ h => projection_unique T center hcv h hmin⟩

end Projection

section Separate
variable {X : I → Type}

def productDomain (D : ∀ i, Set (X i)) : Set ((i : I) → X i) :=
  {x | ∀ i, x i ∈ D i}

variable [Fintype I]

def totalCost (f : ∀ i, X i → ℝ) (x : ∀ i, X i) : ℝ := ∑ i, f i (x i)

/-- For a Cartesian feasible domain and an additive objective, joint
    optimality is exactly independent optimality at every node. -/
theorem independent_iff (D : ∀ i, Set (X i)) (f : ∀ i, X i → ℝ) (x : ∀ i, X i) :
    Minimizes (productDomain D) (totalCost f) x ↔ ∀ i, Minimizes (D i) (f i) (x i) := by
  classical
  constructor
  · intro h i
    refine ⟨h.1 i,?_⟩
    intro z hz
    by_contra! lt
    let y := Function.update x i z
    have yi : y i = z := Function.update_self i z x
    have hy : y ∈ productDomain D := by
      intro j
      by_cases he : j = i
      · subst j
        rwa [yi]
      · rw [show y j = x j from Function.update_of_ne he z x]
        exact h.1 j
    have strict : totalCost f y < totalCost f x := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases he : j = i
        · subst j
          rw [yi]
          exact lt.le
        · rw [show y j = x j from Function.update_of_ne he z x]
      · exact ⟨i, Finset.mem_univ i, by rw [yi]; exact lt⟩
    exact strict.not_le (h.2 y hy)
  · intro h
    exact ⟨fun i => (h i).1,fun y hy => Finset.sum_le_sum (fun i _ => (h i).2 _ (hy i))⟩

/-- Solving each independent metric projection yields the unique joint optimum. -/
theorem independent_projections [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (D : I → Set E) (T : I → E ≃L[ℝ] H) (center : I → E)
    (hne : ∀ i, (D i).Nonempty) (hclosed : ∀ i, IsClosed (D i))
    (hcv : ∀ i, Convex ℝ (D i)) :
    ∃! x, Minimizes (productDomain D) (totalCost (fun i => cost (T i) (center i))) x := by
  have hex (i : I) := projection_exists_unique (T i) (center i) (hne i) (hclosed i) (hcv i)
  choose x hx using fun i => (hex i).exists
  refine ⟨x, (independent_iff D _ x).mpr hx, ?_⟩
  intro y hy
  funext i
  exact (hex i).unique ((independent_iff D _ y).mp hy i) (hx i)

end Separate

section Redundancy

def constrained (legal : Set E) (P : I → E → Prop) (S : Set I) : Set E :=
  {x | x ∈ legal ∧ ∀ i ∈ S, P i x}

/-- The retained rows must imply every omitted row simultaneously on
    the fixed legal domain. No test at the current solution alone suffices. -/
theorem prune_iff (legal : Set E) (P : I → E → Prop) {S U : Set I} (inc : S ⊆ U) :
    constrained legal P S = constrained legal P U ↔
    ∀ x ∈ legal, (∀ i ∈ S, P i x) → ∀ j ∈ U \ S, P j x := by
  constructor
  · intro eq x hx hx' j hj
    have h : x ∈ constrained legal P S := ⟨hx,hx'⟩
    rw [eq] at h
    exact h.2 j hj.1
  · intro h
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      refine ⟨hx,?_⟩
      intro j hj
      by_cases hs : j ∈ S
      · exact hx' j hs
      · exact h x hx hx' j ⟨hj,hs⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨hx,fun i hi => hx' i (inc hi)⟩

theorem prune_minimizers (legal : Set E) (P : I → E → Prop) {S U : Set I}
    (inc : S ⊆ U)
    (redundant : ∀ x ∈ legal, (∀ i ∈ S, P i x) → ∀ j ∈ U \ S, P j x)
    (f : E → ℝ) (x : E) :
    Minimizes (constrained legal P S) f x ↔ Minimizes (constrained legal P U) f x := by
  rw [(prune_iff legal P inc).mpr redundant]

end Redundancy

section Fixed
open RC.Trajectory
variable [Fintype J]

/-- Closedness of a single (3.1) row follows from the clip preimage. -/
theorem row_closed (x : J → ℝ) (c h : ℝ) :
    IsClosed {θ | Row (lin x θ) c h} := by
  have he : {θ | Row (lin x θ) c h} = {θ | clip (lin x θ + c) = h} := by
    ext θ
    exact (clip_preimage _ _ _).symm
  rw [he]
  apply isClosed_eq _ continuous_const
  have hc : Continuous (lin x) :=
    continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_apply j))
  exact continuous_const.min (continuous_const.max (hc.add continuous_const))

theorem lin_combination (x p q : J → ℝ) (a b : ℝ) :
    lin x (a • p + b • q) = a * lin x p + b * lin x q := by
  simp only [lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The saturation cases impose a single half-space, and the interior
    case imposes both. No prior bound on the fixed target is needed. -/
theorem row_convex (x : J → ℝ) (c h : ℝ) :
    Convex ℝ {θ | Row (lin x θ) c h} := by
  intro p hp q hq a b ha hb hab
  have hr := clip_range (lin x p + c)
  rw [(clip_preimage _ _ _).mpr hp] at hr
  have h₁ := (linear_halfspaces _ _ _ hr.1 hr.2).mp hp
  have h₂ := (linear_halfspaces _ _ _ hr.1 hr.2).mp hq
  change Row (lin x (a • p + b • q)) c h
  rw [lin_combination,linear_halfspaces _ _ _ hr.1 hr.2]
  have he : a * (h-c) + b * (h-c) = h-c := by rw [← add_mul,hab,one_mul]
  constructor
  · intro lo
    exact he.ge.trans (add_le_add (mul_le_mul_of_nonneg_left (h₁.1 lo) ha)
      (mul_le_mul_of_nonneg_left (h₂.1 lo) hb))
  · intro hi
    exact (add_le_add (mul_le_mul_of_nonneg_left (h₁.2 hi) ha)
      (mul_le_mul_of_nonneg_left (h₂.2 hi) hb)).trans he.le

/-- The minimizer is over the original recurrent realizations, not
    an independent family of parameters for distinct time indices. -/
theorem unique_trajectory_implementation
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (init : R → I → ℝ) (b : (J → ℝ) → R → ℕ → (I → ℝ) → I → ℝ)
    (T : R → ℕ) (target : R → ℕ → I → ℝ)
    (x : R → ℕ → I → J → ℝ) (c : R → ℕ → I → ℝ)
    (start : ∀ r, target r 0 = init r)
    (aff : ∀ θ r t i, t < T r → b θ r t (target r t) i = lin (x r t i) θ + c r t i)
    (legal : Set (J → ℝ)) (closed : IsClosed legal) (conv : Convex ℝ legal)
    (metric : (J → ℝ) ≃L[ℝ] H) (center : J → ℝ)
    (hne : ∃ θ ∈ legal, ∀ r t i, t < T r →
      Row (lin (x r t i) θ) (c r t i) (target r (t+1) i)) :
    ∃! θ, Minimizes {p | p ∈ legal ∧ ∀ r t, t ≤ T r →
      trace init b p r t = target r t} (cost metric center) θ := by
  rw [exact_trajectory init b T target x c start aff legal]
  apply projection_exists_unique metric center (D := {θ | θ ∈ legal ∧ ∀ r t i, t < T r →
    Row (lin (x r t i) θ) (c r t i) (target r (t+1) i)}) hne
  · rw [Set.setOf_and, Set.setOf_mem_eq]
    apply closed.inter
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro r
    apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro _
    exact row_closed _ _ _
  · rw [Set.setOf_and, Set.setOf_mem_eq]
    apply conv.inter
    simp only [Set.setOf_forall]
    apply convex_iInter
    intro r
    apply convex_iInter
    intro t
    apply convex_iInter
    intro i
    apply convex_iInter
    intro _
    exact row_convex _ _ _

end Fixed
end RC.Optimization
end
