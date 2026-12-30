import ErrorBounds

/-! Restrict Lipschitz continuity in 4.15 to the declared forward invariant
reference domain, without an extension to the ambient metric space. -/
set_option autoImplicit false
namespace RC.ErrorBounds
open Filter
variable {A X Z : Type} [PseudoMetricSpace Z]
theorem on_domain (π : X → Z) (F : A → X → X) (T : A → Z → Z)
    (D : Set X) (R : Set Z) (η L : A → ℝ) (inv : ∀ a x, x ∈ D → F a x ∈ D)
    (refInv : ∀ a x, x ∈ R → T a x ∈ R) (image : ∀ x ∈ D, π x ∈ R)
    (sim : ∀ a x, x ∈ D → dist (π (F a x)) (T a (π x)) ≤ η a)
    (lip : ∀ a, ∀ z ∈ R, ∀ y ∈ R, dist (T a z) (T a y) ≤ L a * dist z y)
    (sign : ∀ a, 0 ≤ L a) (u : ℕ → A) (H : ℕ → X) (z : ℕ → Z)
    (start : H 0 ∈ D) (startZ : z 0 ∈ R)
    (physical : ∀ n, H (n+1) = F (u n) (H n))
    (ref : ∀ n, z (n+1) = T (u n) (z n)) :
    let e := fun n => dist (π (H n)) (z n)
    (∀ n, e (n+1) ≤ L (u n) * e n + η (u n)) ∧
    (∀ n, e n ≤ errorBound (L ∘ u) (η ∘ u) (e 0) n) ∧
      ∀ l d : ℝ, (∀ a, L a ≤ l) → l < 1 → (∀ a, η a ≤ d) →
        (∀ n, e n ≤ geometric l d (e 0) n) ∧ limsup e atTop ≤ d/(1-l) := by
  intro e
  have inside (n : ℕ) : H n ∈ D ∧ z n ∈ R := by
    induction n with
    | zero => exact ⟨start,startZ⟩
    | succ n ih =>
      rw [physical,ref]
      exact ⟨inv _ _ ih.1,refInv _ _ ih.2⟩
  have step (n : ℕ) : e (n+1) ≤ L (u n) * e n + η (u n) := by
    dsimp [e]
    rw [physical,ref,add_comm]
    exact (dist_triangle _ (T (u n) (π (H n))) _).trans
      (add_le_add (sim _ _ (inside n).1) (lip _ _ (image _ (inside n).1) _ (inside n).2))
  refine ⟨step,product_estimate (fun n => sign (u n)) step,?_⟩
  intro l d hL small hη
  have pos := (sign (u 0)).trans (hL _)
  have ne (n : ℕ) : 0 ≤ e n := dist_nonneg
  have one (n : ℕ) : e (n+1) ≤ l * e n + d :=
    (step n).trans (add_le_add (mul_le_mul_of_nonneg_right (hL _) (ne n)) (hη _))
  exact ⟨geometric_estimate pos small one,limsup_estimate ne pos small one⟩
end RC.ErrorBounds
