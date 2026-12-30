import Weighted
import InverseLink
import Mathlib.Data.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! §2.2 and §3.1. Each finite Gaussian group has its own dimension,
scale and selection map. The readout is a function of selected entries
of a window. A deformation invisible to a single group need not be
invisible to its competitors or dynamically reachable. -/
set_option autoImplicit false
noncomputable section
namespace RC.Gaussian
open scoped RealInnerProductSpace
open RC.Weighted

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S : E →ₗ[ℝ] E}

theorem inverse_spd (s : SPD S) : SPD (invert s).toLinearMap := by
  constructor
  · intro x y
    have e := s.symm (invert s x) (invert s y)
    rw [invert_spec,invert_spec] at e
    exact e.symm
  · intro x ne
    have nn : invert s x ≠ 0 := fun eq => ne (by rw [← invert_spec s x,eq,map_zero])
    have h := s.pos _ nn
    rw [invert_spec,real_inner_comm] at h
    exact h

def square (s : SPD S) (μ z : E) := ⟪z-μ,invert s (z-μ)⟫

def fire (s : SPD S) (μ z : E) := Real.exp (-square s μ z / 2)

theorem square_nonnegative (s : SPD S) (μ z : E) : 0 ≤ square s μ z := by
  rw [square,real_inner_comm]
  exact (inverse_spd s).nonneg _

theorem square_zero (s : SPD S) (μ z : E) : square s μ z = 0 ↔ z = μ := by
  constructor
  · intro h
    rw [square,real_inner_comm] at h
    exact sub_eq_zero.mp ((inverse_spd s).eq_zero h)
  · rintro rfl
    simp [square]

theorem maximum_at_center (s : SPD S) (μ z : E) :
    0 < fire s μ z ∧ fire s μ z ≤ 1 ∧ (fire s μ z = 1 ↔ z = μ) := by
  unfold fire
  refine ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (by linarith [square_nonnegative s μ z]), ?_⟩
  rw [Real.exp_eq_one_iff, ← square_zero s μ z]
  constructor <;> intro h <;> linarith

theorem strictly_decreasing (s : SPD S) (μ x y : E)
    (h : square s μ x < square s μ y) : fire s μ y < fire s μ x :=
  Real.exp_lt_exp.mpr (by linarith)

theorem eligible (s : SPD S) (μ z : E) (ρ : ℝ) :
    square s μ z ≤ ρ ↔ Real.exp (-ρ / 2) ≤ fire s μ z := by
  rw [fire,Real.exp_le_exp]
  constructor <;> intro h <;> linarith

theorem along (s : SPD S) (μ v : E) (a : ℝ) :
    square s μ (μ+a • v) = a^2 * square s 0 v := by
  unfold square
  rw [add_sub_cancel_left,sub_zero,map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

theorem farther (s : SPD S) (μ v : E) (nv : v ≠ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    fire s μ (μ+b • v) < fire s μ (μ+a • v) := by
  apply strictly_decreasing
  rw [along,along]
  have pos := lt_of_le_of_ne (square_nonnegative s 0 v) (Ne.symm (mt (square_zero s 0 v).mp nv))
  exact mul_lt_mul_of_pos_right (by nlinarith) pos

/-- This sublevel set is the ellipsoid in selected coordinates.
At zero threshold it collapses to a point, and below zero it is empty. -/
theorem ellipsoid (s : SPD S) (μ : E) (ρ : ℝ) :
    Convex ℝ {z | square s μ z ≤ ρ} := by
  intro x hx y hy a b ha hb hab
  change square s μ x ≤ ρ at hx
  change square s μ y ≤ ρ at hy
  change square s μ (a • x+b • y) ≤ ρ
  have d : a • x+b • y-μ = a • (x-μ)+b • (y-μ) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
  have e : square s μ (a • x+b • y) = a*square s μ x + b*square s μ y -
      a*b*square s y x := by
    have e' : x-y = (x-μ)-(y-μ) := (sub_sub_sub_cancel_right _ _ _).symm
    unfold square
    rw [d,e']
    simp only [map_add,map_sub,map_smul,inner_add_left,inner_add_right,
      inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
    rw [show b = 1-a by linarith]
    ring
  rw [e]
  calc
    _ ≤ a*ρ + b*ρ := (sub_le_self _ (mul_nonneg (mul_nonneg ha hb)
      (square_nonnegative s y x))).trans (add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb))
    _ = ρ := by rw [← add_mul,hab,one_mul]

variable {I C : Type}
abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- I can be a product of a node index and a time lag. -/
structure Group (I : Type) where
  n : ℕ
  pick : Fin n → I
  center : Coordinates n
  scale : Coordinates n →ₗ[ℝ] Coordinates n
  positive : SPD scale
  bias : ℝ
  threshold : ℝ

def Group.select (g : Group I) (Z : I → ℝ) : Coordinates g.n :=
  (WithLp.equiv 2 _).symm (fun j => Z (g.pick j))

def Group.q (g : Group I) (Z : I → ℝ) := square g.positive g.center (g.select Z)
def Group.score (g : Group I) (Z : I → ℝ) := -g.q Z/2 + g.bias
def Group.activation (g : Group I) (Z : I → ℝ) := fire g.positive g.center (g.select Z)
def Group.area (g : Group I) := {Z | g.q Z ≤ g.threshold}

theorem selection_matrix [Fintype I] [DecidableEq I] (g : Group I)
    (Z : I → ℝ) (j : Fin g.n) :
    g.select Z j = ∑ i, (if g.pick j = i then (1 : ℝ) else 0) * Z i := by
  change Z (g.pick j) = _
  simp

theorem same_selected (g : Group I) {X Y : I → ℝ} (h : ∀ j, X (g.pick j) = Y (g.pick j)) :
    g.select X = g.select Y := by
  unfold Group.select
  rw [funext h]

theorem invisible (g : Group I) (Z d : I → ℝ)
    (hidden : ∀ j, d (g.pick j) = 0) :
    g.q (Z+d) = g.q Z ∧ g.activation (Z+d) = g.activation Z ∧
      g.score (Z+d) = g.score Z ∧ (Z+d ∈ g.area ↔ Z ∈ g.area) := by
  have eq : g.select (Z+d) = g.select Z := same_selected g
    (fun j => by rw [Pi.add_apply,hidden,add_zero])
  simp only [Group.q, Group.activation, Group.score, Group.area,Set.mem_setOf_eq,eq,true_and]

theorem area_rule (g : Group I) (Z : I → ℝ) :
    Z ∈ g.area ↔ Real.exp (-g.threshold/2) ≤ g.activation Z :=
  eligible g.positive g.center (g.select Z) g.threshold

theorem one_group_convex (g : Group I) : Convex ℝ g.area := by
  intro x hx y hy a b ha hb hab
  have eq : g.select (a • x + b • y) = a • g.select x + b • g.select y := by
    apply PiLp.ext
    intro j
    rfl
  change square g.positive g.center (g.select _) ≤ g.threshold
  rw [eq]
  exact ellipsoid g.positive g.center g.threshold (x := g.select x) (y := g.select y) hx hy ha hb hab

def stats (G : C → Group I) (Z : I → ℝ) : InverseLink.Statistics C :=
  ⟨fun c => (G c).q Z,fun c => (G c).threshold,fun c => (G c).score Z⟩

def target (G : C → Group I) (y : C) (u v : ℝ) :=
  {Z | (G y).q Z ≤ (G y).threshold-u ∧
    ∀ c, c ≠ y → v ≤ (G y).score Z - (G c).score Z}

theorem target_iff (G : C → Group I) (y : C) (u v : ℝ) (Z : I → ℝ) :
    Z ∈ target G y u v ↔ InverseLink.Margin (stats G Z) u v (some y) := Iff.rfl

theorem target_decision (G : C → Group I) {y : C} {u v : ℝ} (hu : 0 < u)
    (hv : 0 < v) {Z : I → ℝ} (h : Z ∈ target G y u v)
    {a : Option C} (law : Protocol.Valid (stats G Z).q (stats G Z).ρ (stats G Z).s a) :
    a = some y :=
  Protocol.strict_decodes law
    (InverseLink.margin_strict _ hu hv _ ((target_iff _ _ _ _ _).mp h))

theorem silence (G : C → Group I) {u : ℝ} (hu : 0 < u)
    {Z : I → ℝ} (h : ∀ c, (G c).threshold + u ≤ (G c).q Z)
    {a : Option C} (law : Protocol.Valid (stats G Z).q (stats G Z).ρ (stats G Z).s a) :
    a = none := by
  apply Protocol.strict_decodes law
  change ∀ c, (G c).threshold < (G c).q Z
  intro c
  linarith [h c]

theorem target_invisible (G : C → Group I) (y : C) (u v : ℝ) (Z d : I → ℝ)
    (hidden : ∀ c j, d ((G c).pick j) = 0) :
    Z+d ∈ target G y u v ↔ Z ∈ target G y u v := by
  have eq (c : C) : (G c).q (Z+d) = (G c).q Z := (invisible _ Z d (hidden c)).1
  simp only [target,Set.mem_setOf_eq,Group.score,eq]

theorem collapse (s : SPD S) (μ : E) :
    {z | square s μ z ≤ 0} = {μ} := by
  ext z
  change square s μ z ≤ 0 ↔ z = μ
  rw [← square_zero s μ z]
  exact ⟨fun h => le_antisymm h (square_nonnegative s μ z), Eq.le⟩

theorem no_negative_threshold (s : SPD S) (μ : E) {ρ : ℝ} (hr : ρ < 0) :
    {z | square s μ z ≤ ρ} = ∅ := by
  ext z
  exact iff_of_false (fun h => (not_le_of_gt hr)
    ((square_nonnegative s μ z).trans h)) id

/-- A positive threshold admits a nontrivial interval along any specified
nonzero direction, with the radius measured in that direction. -/
theorem tolerance (s : SPD S) (μ v : E) (nv : v ≠ 0) {ρ : ℝ} (hr : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, |a| ≤ r → square s μ (μ+a • v) ≤ ρ := by
  have hp := lt_of_le_of_ne (square_nonnegative s 0 v) (Ne.symm (mt (square_zero s 0 v).mp nv))
  have pos := div_pos hr hp
  refine ⟨Real.sqrt (ρ / square s 0 v),Real.sqrt_pos.mpr pos,fun a ha => ?_⟩
  rw [along,← le_div_iff₀ hp]
  have e := pow_le_pow_left₀ (abs_nonneg a) ha 2
  rwa [sq_abs,Real.sq_sqrt pos.le] at e

theorem score_decreases (g : Group I) {X Y : I → ℝ} (h : g.q X < g.q Y) :
    g.score Y < g.score X ∧ g.activation Y < g.activation X := by
  constructor
  · unfold Group.score
    linarith
  exact strictly_decreasing g.positive g.center (g.select X) (g.select Y) h

/-- Coordinates not read by any group can be modified freely for this
decision. This statement makes no assertion about future state updates. -/
theorem replace_unread [DecidableEq I] (G : C → Group I) (y : C) (u v : ℝ)
    (Z : I → ℝ) (i : I) (unused : ∀ c j, (G c).pick j ≠ i) (r : ℝ) :
    Function.update Z i r ∈ target G y u v ↔ Z ∈ target G y u v := by
  have eq (c : C) : (G c).q (Function.update Z i r) = (G c).q Z := by
    have e := same_selected (G c) (X := Function.update Z i r) (Y := Z)
      (fun j => Function.update_of_ne (unused c j) _ _)
    rw [Group.q,Group.q,e]
  simp only [target,Set.mem_setOf_eq,Group.score,eq]

end RC.Gaussian
end
