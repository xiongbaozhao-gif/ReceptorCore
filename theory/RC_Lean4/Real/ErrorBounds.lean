import Execution
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
Theorem 4.15. Time-varying finite products, contraction and limsup.
A second formulation explicitly separates the old-structure update from
the commit into a potentially different state space.
-/
set_option autoImplicit false
noncomputable section
namespace RC.ErrorBounds
open RC.Execution Filter
open scoped Topology

def errorBound (L d : ℕ → ℝ) (initial : ℝ) (T : ℕ) : ℝ :=
  (∏ i ∈ Finset.range T, L i) * initial +
    ∑ j ∈ Finset.range T, d j * ∏ t ∈ Finset.Ico (j+1) T, L t

theorem errorBound_zero (L d : ℕ → ℝ) (x : ℝ) : errorBound L d x 0 = x := by
  simp [errorBound]

theorem errorBound_succ (L d : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    errorBound L d x (n+1) = L n * errorBound L d x n + d n := by
  unfold errorBound
  rw [Finset.prod_range_succ,Finset.sum_range_succ,Finset.Ico_self,Finset.prod_empty,mul_one]
  have fact :
      (∑ j ∈ Finset.range n, d j * ∏ i ∈ Finset.Ico (j+1) (n+1), L i) =
      L n * ∑ j ∈ Finset.range n, d j * ∏ i ∈ Finset.Ico (j+1) n, L i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.prod_Ico_succ_top (show j+1 ≤ n from Finset.mem_range.mp hj)]
    ring
  rw [fact]
  ring

theorem product_estimate {e L d : ℕ → ℝ} (sign : ∀ n, 0 ≤ L n)
    (one : ∀ n, e (n+1) ≤ L n * e n + d n) (T : ℕ) :
    e T ≤ errorBound L d (e 0) T := by
  induction T with
  | zero => rw [errorBound_zero]
  | succ n ih =>
    rw [errorBound_succ]
    exact (one n).trans (add_le_add_right (mul_le_mul_of_nonneg_left ih (sign n)) _)

def geometric (L η x : ℝ) (T : ℕ) := L^T * x + η * (1-L^T)/(1-L)

theorem geometric_succ {L : ℝ} (hL : L < 1) (η x : ℝ) (n : ℕ) :
    geometric L η x (n+1) = L * geometric L η x n + η := by
  have cancel : (1-L) * (η/(1-L)) = η := mul_div_cancel₀ _ (sub_pos.mpr hL).ne'
  unfold geometric
  rw [pow_succ]
  have h : ∀ z : ℝ, η * z / (1-L) = z * (η / (1-L)) :=
    fun z => by rw [mul_comm η z, mul_div_assoc]
  rw [h,h]
  linarith

theorem geometric_estimate {e : ℕ → ℝ} {L η : ℝ} (h0 : 0 ≤ L) (hL : L < 1)
    (one : ∀ n, e (n+1) ≤ L * e n + η) (T : ℕ) :
    e T ≤ geometric L η (e 0) T := by
  induction T with
  | zero => simp [geometric]
  | succ n ih =>
    rw [geometric_succ hL]
    exact (one n).trans (add_le_add_right (mul_le_mul_of_nonneg_left ih h0) _)

theorem geometric_limit {L : ℝ} (h0 : 0 ≤ L) (hL : L < 1) (η x : ℝ) :
    Tendsto (geometric L η x) atTop (𝓝 (η/(1-L))) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one h0 hL
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := (hp.mul_const x).add (((h1.sub hp).const_mul η).div_const (1-L))
  simpa [geometric] using h

theorem limsup_estimate {e : ℕ → ℝ} {L η : ℝ} (sign : ∀ t, 0 ≤ e t)
    (h0 : 0 ≤ L) (hL : L < 1) (one : ∀ n, e (n+1) ≤ L * e n + η) :
    limsup e atTop ≤ η/(1-L) := by
  have h := geometric_limit h0 hL η (e 0)
  have upper : e ≤ᶠ[atTop] geometric L η (e 0) :=
    Eventually.of_forall (geometric_estimate h0 hL one)
  exact (limsup_le_limsup upper (isCoboundedUnder_le_of_le _ sign)
    h.isBoundedUnder_le).trans_eq h.limsup_eq

section Trajectories
variable {A X Z : Type} [PseudoMetricSpace Z]

/-- Instantiation of both bounds for real trajectories on a forward-invariant
domain. No existence of exact agreement or convergence is assumed. -/
theorem theorem_4_15 (π : X → Z) (F : A → X → X) (T : A → Z → Z)
    (D : Set X) (η L : A → ℝ) (inv : ∀ a x, x ∈ D → F a x ∈ D)
    (sim : ∀ a x, x ∈ D → dist (π (F a x)) (T a (π x)) ≤ η a)
    (lip : ∀ a z y, dist (T a z) (T a y) ≤ L a * dist z y)
    (sign : ∀ a, 0 ≤ L a) (u : ℕ → A) (H : ℕ → X) (z : ℕ → Z)
    (start : H 0 ∈ D) (physical : ∀ n, H (n+1) = F (u n) (H n))
    (ref : ∀ n, z (n+1) = T (u n) (z n)) :
    let e := fun n => dist (π (H n)) (z n)
    (∀ n, e n ≤ errorBound (L ∘ u) (η ∘ u) (e 0) n) ∧
      ∀ l d : ℝ, (∀ a, L a ≤ l) → l < 1 → (∀ a, η a ≤ d) →
        (∀ n, e n ≤ geometric l d (e 0) n) ∧ limsup e atTop ≤ d/(1-l) := by
  intro e
  have step := error_recurrence π F T D η L inv sim lip u H z start physical ref
  refine ⟨product_estimate (fun n => sign (u n)) (fun n => (step n).2),?_⟩
  intro l d hL small hη
  have pos := (sign (u 0)).trans (hL _)
  have ne (n : ℕ) : 0 ≤ e n := dist_nonneg
  have one (n : ℕ) : e (n+1) ≤ l * e n + d :=
    (step n).2.trans (add_le_add (mul_le_mul_of_nonneg_right (hL _) (ne n)) (hη _))
  exact ⟨geometric_estimate pos small one, limsup_estimate ne pos small one⟩

end Trajectories

section ChangingState
variable {Z : Type} {X : ℕ → Type}

/-- The old state advances before a commit. The two representations may have
different source types, but their images live in a single metric space. -/
theorem edited [PseudoMetricSpace Z]
    (π : ∀ t, X t → Z) (update : ∀ t, X t → X t)
    (commit : ∀ t, X t → X (t+1)) (D : ∀ t, Set (X t)) (T : ℕ → Z → Z)
    (H : ∀ t, X t) (z : ℕ → Z) (η L ζ : ℕ → ℝ)
    (init : H 0 ∈ D 0) (inv : ∀ t x, x ∈ D t → commit t (update t x) ∈ D (t+1))
    (forward : ∀ t, H (t+1) = commit t (update t (H t)))
    (ref : ∀ t, z (t+1) = T t (z t))
    (sim : ∀ t x, x ∈ D t → dist (π t (update t x)) (T t (π t x)) ≤ η t)
    (align : ∀ t x, x ∈ D t →
      dist (π (t+1) (commit t (update t x))) (π t (update t x)) ≤ ζ (t+1))
    (lip : ∀ t v w, dist (T t v) (T t w) ≤ L t * dist v w)
    (sign : ∀ t, 0 ≤ L t) :
    let e := fun t => dist (π t (H t)) (z t)
    (∀ t, e (t+1) ≤ L t * e t + η t + ζ (t+1)) ∧
      ∀ n, e n ≤ errorBound L (fun t => η t + ζ (t+1)) (e 0) n := by
  intro e
  have live (t : ℕ) : H t ∈ D t := by
    induction t with
    | zero => exact init
    | succ t ih =>
      rw [forward]
      exact inv t _ ih
  have step (t : ℕ) : e (t+1) ≤ L t * e t + η t + ζ (t+1) := by
    have pre := step_bound (π := π t) (F := update t) (T := T t)
      (sim t) (lip t) (H t) (live t) (z t)
    unfold e
    rw [forward,ref]
    exact alignment_jump (π t) (π (t+1)) (align t (H t) (live t)) pre
  exact ⟨step, product_estimate sign (fun t => by rw [← add_assoc]; exact step t)⟩

/-- Zero error under exact intertwining, without needing contraction. -/
theorem exact_edited (π : ∀ t, X t → Z) (update : ∀ t, X t → X t)
    (commit : ∀ t, X t → X (t+1)) (D : ∀ t, Set (X t)) (T : ℕ → Z → Z)
    (H : ∀ t, X t) (z : ℕ → Z)
    (init : H 0 ∈ D 0) (start : π 0 (H 0) = z 0)
    (inv : ∀ t x, x ∈ D t → commit t (update t x) ∈ D (t+1))
    (forward : ∀ t, H (t+1) = commit t (update t (H t)))
    (ref : ∀ t, z (t+1) = T t (z t))
    (sim : ∀ t x, x ∈ D t → π t (update t x) = T t (π t x))
    (align : ∀ t x, x ∈ D t → π (t+1) (commit t (update t x)) = π t (update t x)) :
    ∀ t, H t ∈ D t ∧ π t (H t) = z t := by
  intro t
  induction t with
  | zero => exact ⟨init,start⟩
  | succ t ih =>
    rw [forward,ref]
    refine ⟨inv t _ ih.1,?_⟩
    rw [align t _ ih.1,sim t _ ih.1,ih.2]

end ChangingState
end RC.ErrorBounds
