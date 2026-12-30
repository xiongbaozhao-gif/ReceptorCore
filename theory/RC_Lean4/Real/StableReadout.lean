import Execution

/-! Continuous representation with an evolving state type. The next update
uses the ACTUAL decoded symbol; equality with the target branch is proved.
The pointwise bounds need only hold on its declared invariant domains. -/
set_option autoImplicit false
noncomputable section
namespace RC.StableReadout
open RC.Protocol RC.Execution
variable {X Z C : Type} [PseudoMetricSpace Z]

structure Detector (X Z C : Type) where
  q : X → C → ℝ
  ρ : X → C → ℝ
  s : X → C → ℝ
  out : X → Option C
  valid : ∀ x, Valid (q x) (ρ x) (s x) (out x)
  ideal : C → Z → ℝ
  residual : C → Z → ℝ
  ξ : C → ℝ
  K : C → ℝ
  ζ : C → ℝ
  B : C → ℝ

def Accurate (D : Detector X Z C) (π : X → Z) (U : Set X) : Prop :=
  ∀ c, 0 ≤ D.K c ∧ 0 ≤ D.B c ∧
    (∀ z w, |D.ideal c z - D.ideal c w| ≤ D.K c * dist z w) ∧
    (∀ z w, |D.residual c z - D.residual c w| ≤ D.B c * dist z w) ∧
    (∀ x ∈ U, |D.s x c - D.ideal c (π x)| ≤ D.ξ c) ∧
    ∀ x ∈ U, |(D.q x c - D.ρ x c) - D.residual c (π x)| ≤ D.ζ c

def Adequate (D : Detector X Z C) (z : Z) (e : ℝ) : Option C → Prop
  | none => ∀ c, D.ζ c + D.B c * e < D.residual c z
  | some y => D.residual y z + (D.ζ y + D.B y * e) ≤ 0 ∧
    ∀ c, c ≠ y → D.ξ y + D.ξ c + (D.K y + D.K c) * e < D.ideal y z - D.ideal c z

theorem decode {D : Detector X Z C} {π : X → Z} {U : Set X} (acc : Accurate D π U)
    {x : X} {z : Z} {e : ℝ} (hx : x ∈ U) (err : dist (π x) z ≤ e)
    {y : Option C} (gap : Adequate D z e y) : D.out x = y := by
  have hq (c : C) : |(D.q x c - D.ρ x c) - D.residual c z| ≤ D.ζ c + D.B c * e := by
    obtain ⟨_,b,_,l,_,a⟩ := acc c
    exact score_bound π (D.residual c) (fun u => D.q u c - D.ρ u c) x z b err (a x hx) l
  have hs (c : C) : |D.s x c - D.ideal c z| ≤ D.ξ c + D.K c * e := by
    obtain ⟨k,_,l,_,a,_⟩ := acc c
    exact score_bound π (D.ideal c) (fun u => D.s u c) x z k err (a x hx) l
  cases y with
  | none =>
    exact correct_silence (ideal := fun c => D.residual c z)
      (err := fun c => D.ζ c + D.B c * e) (D.valid x) hq gap
  | some y =>
    exact correct_symbol (ideal := fun c => D.ideal c z)
      (ξ := D.ξ) (K := D.K) (e := e) (D.valid x) (hq y) gap.1 hs gap.2

/-- Updates may change the dimension at any step. aligned t x measures the
representation before committing the edit and pi (t+1) afterwards. -/
theorem closed_loop {S : ℕ → Type} (D : ∀ t, Detector (S t) Z C)
    (U : ∀ t, Set (S t)) (π : ∀ t, S t → Z) (aligned : ∀ t, S t → Z)
    (step : ∀ t, S t → Option C → S (t+1)) (T : ℕ → Z → Z)
    (label : ℕ → Option C) (x : ∀ t, S t) (z : ℕ → Z) (e L η j : ℕ → ℝ)
    (start : x 0 ∈ U 0) (init : dist (π 0 (x 0)) (z 0) ≤ e 0)
    (forward : ∀ t, x (t+1) = step t (x t) ((D t).out (x t)))
    (ref : ∀ t, z (t+1) = T t (z t))
    (inv : ∀ t u, u ∈ U t → step t u (label t) ∈ U (t+1))
    (one : ∀ t u, u ∈ U t → dist (aligned t u) (T t (π t u)) ≤ η t)
    (jump : ∀ t u, u ∈ U t → dist (π (t+1) (step t u (label t))) (aligned t u) ≤ j t)
    (lip : ∀ t v w, dist (T t v) (T t w) ≤ L t * dist v w)
    (pos : ∀ t, 0 ≤ L t)
    (allowance : ∀ t, L t * e t + η t + j t ≤ e (t+1))
    (acc : ∀ t, Accurate (D t) (π t) (U t))
    (margin : ∀ t, Adequate (D t) (z t) (e t) (label t)) :
    ∀ t, x t ∈ U t ∧ dist (π t (x t)) (z t) ≤ e t ∧ (D t).out (x t) = label t := by
  have recover (t : ℕ) (hu : x t ∈ U t) (he : dist (π t (x t)) (z t) ≤ e t) :=
    decode (acc t) hu he (margin t)
  intro t
  induction t with
  | zero => exact ⟨start,init,recover 0 start init⟩
  | succ t ih =>
    have next : x (t+1) = step t (x t) (label t) := (forward t).trans (congrArg _ ih.2.2)
    have hu : x (t+1) ∈ U (t+1) := by rw [next];exact inv t _ ih.1
    have hs := (lip t (π t (x t)) (z t)).trans (mul_le_mul_of_nonneg_left ih.2.1 (pos t))
    have ha := (dist_triangle _ _ _).trans (add_le_add (one t _ ih.1) hs)
    have hb := (dist_triangle _ _ _).trans (add_le_add (jump t _ ih.1) ha)
    have he : dist (π (t+1) (x (t+1))) (z (t+1)) ≤ e (t+1) := by
      rw [next,ref]
      exact hb.trans (by rw [add_comm (j t),add_comm (η t)]; exact allowance t)
    exact ⟨hu,he,recover (t+1) hu he⟩

end RC.StableReadout
