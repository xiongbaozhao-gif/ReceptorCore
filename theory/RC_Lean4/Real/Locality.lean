import Trajectory
import Protocol

/-! A path is necessary for a propagated change. Feedback inputs must agree
or be included in an enlarged state. The converse can fail by cancellation
or saturation. -/
set_option autoImplicit false
noncomputable section
namespace RC.Locality
open RC.Trajectory
variable {I A : Type} [Fintype I] [Fintype A]
variable (W : I → I → ℝ) (E : I → A → ℝ) (B : A → I → I → ℝ)
  (u : ℕ → A → ℝ)

def edge (t : ℕ) (j i : I) : Prop :=
  W i j ≠ 0 ∨ ∃ a, u t a ≠ 0 ∧ B a i j ≠ 0

def step (t : ℕ) (h : I → ℝ) (i : I) := clip (drive W E B (u t) h i)

theorem support (t : ℕ) (h k : I → ℝ) (i : I)
    (agree : ∀ j, edge W B u t j i → h j = k j) :
    step W E B u t h i = step W E B u t k i := by
  unfold step
  rw [fixed_input_affine,fixed_input_affine]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : edge W B u t j i
  · rw [agree j e]
  have a0 : W i j = 0 := by by_contra ne; exact e (.inl ne)
  have b0 : (∑ a, u t a * B a i j) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    by_cases v : u t a = 0
    · rw [v,zero_mul]
    have b : B a i j = 0 := by by_contra ne; exact e (.inr ⟨a,v,ne⟩)
    rw [b,mul_zero]
  simp only [a0,b0,zero_add,zero_mul]

theorem time_path (H G : ℕ → I → ℝ)
    (h : ∀ t, H (t+1) = step W E B u t (H t))
    (g : ∀ t, G (t+1) = step W E B u t (G t))
    (t : ℕ) (i : I) (d : H t i ≠ G t i) :
    Protocol.reaches (edge W B u) (fun j => H 0 j ≠ G 0 j) t i :=
  Protocol.propagation _ _ (support W E B u) _ _ h g t i d

theorem saturation_cancels {x y : ℝ}
    (sat : (1 ≤ x ∧ 1 ≤ y) ∨ (x ≤ -1 ∧ y ≤ -1)) : clip x = clip y := by
  rcases sat with ⟨a,b⟩|⟨a,b⟩
  · rw [clip,clip,min_eq_left (a.trans (le_max_right _ _)),
      min_eq_left (b.trans (le_max_right _ _))]
  · rw [clip,clip,max_eq_left a,max_eq_left b]
end RC.Locality
