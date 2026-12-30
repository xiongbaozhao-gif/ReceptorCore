import Optimization
import Mathlib.Data.EReal.Basic

/-!
§3.4.4. The extended real supremum has the correct semantics for an empty
or unbounded retained domain. Its ordinary real form requires both side
conditions. The objective may involve the full parameter vector.
-/
set_option autoImplicit false
noncomputable section
namespace RC.SupRow
open RC.Optimization
variable {X I J : Type}

def upper (D : Set X) (v : X → ℝ) : EReal := ⨆ x : D, (v x.val : EReal)

theorem upper_iff (D : Set X) (v : X → ℝ) (b : ℝ) :
    upper D v ≤ (b : EReal) ↔ ∀ x ∈ D, v x ≤ b := by
  unfold upper
  rw [iSup_le_iff]
  constructor
  · exact fun h x hx => EReal.coe_le_coe_iff.mp (h ⟨x,hx⟩)
  · exact fun h x => EReal.coe_le_coe_iff.mpr (h x.val x.property)

theorem real_iff (D : Set X) (v : X → ℝ) (b : ℝ)
    (ne : D.Nonempty) (bdd : BddAbove (v '' D)) :
    sSup (v '' D) ≤ b ↔ upper D v ≤ (b : EReal) := by
  rw [upper_iff]
  constructor
  · exact fun h x hx => (le_csSup bdd (Set.mem_image_of_mem v hx)).trans h
  · intro h
    apply csSup_le (ne.image v)
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx

/-- A single row can be deleted exactly when the retained-domain supremum
passes its bound. The left side may be used even with an empty domain. -/
theorem delete_iff (D : Set X) (v : X → ℝ) (b : ℝ) :
    upper D v ≤ (b : EReal) ↔ {x | x ∈ D ∧ v x ≤ b} = D := by
  rw [upper_iff]
  constructor
  · intro h
    exact Set.ext fun x => ⟨fun p => p.1,fun hx => ⟨hx,h x hx⟩⟩
  · intro eq x hx
    have h : x ∈ {u | u ∈ D ∧ v u ≤ b} := eq.symm ▸ hx
    exact h.2

theorem linear_row [Fintype J] (D : Set (J → ℝ)) (a : J → ℝ) (b : ℝ)
    (h : upper D (RC.Trajectory.lin a) ≤ (b : EReal)) :
    {x | x ∈ D ∧ RC.Trajectory.lin a x ≤ b} = D ∧
    ∀ f : (J → ℝ) → ℝ, ∀ x,
      Minimizes {u | u ∈ D ∧ RC.Trajectory.lin a u ≤ b} f x ↔ Minimizes D f x := by
  have eq := (delete_iff D _ _).mp h
  exact ⟨eq,fun _ _ => by rw [eq]⟩

/-- Several rows may be dropped together only if all are implied on
the common retained domain, not just one at a time in the original domain. -/
theorem simultaneous (legal : Set X) (a : I → X → ℝ) (b : I → ℝ)
    {S U : Set I} (inc : S ⊆ U) :
    let P := fun i x => a i x ≤ b i
    constrained legal P S = constrained legal P U ↔
      ∀ j ∈ U \ S, upper (constrained legal P S) (a j) ≤ (b j : EReal) := by
  intro P
  rw [prune_iff legal P inc]
  constructor
  · intro h j hj
    exact (upper_iff _ _ _).mpr fun x hx => h x hx.1 hx.2 j hj
  · intro h x hx hs j hj
    exact (upper_iff _ _ _).mp (h j hj) x ⟨hx,hs⟩

end RC.SupRow
