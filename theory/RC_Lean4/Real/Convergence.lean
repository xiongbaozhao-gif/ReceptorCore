import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Minimum-norm linearized inequality corrections.
    Real Hilbert parameter space, finite Euclidean vector of constraints.
    The factor 1/2 is derived along the segment; no Taylor remainder is assumed. -/
set_option autoImplicit false

noncomputable section
namespace RC.Convergence

open Set Metric Filter
open scoped Topology

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

abbrev Scores (ι : Type) := EuclideanSpace ℝ ι

/-- Euclidean length of the negative part. -/
def violation (v : Scores ι) : ℝ := Real.sqrt (∑ i, max (-v i) 0 ^ 2)

theorem violation_nonneg (v : Scores ι) : 0 ≤ violation v := Real.sqrt_nonneg _

theorem violation_continuous : Continuous (violation (ι := ι)) := by
  unfold violation
  apply Continuous.sqrt
  apply continuous_finset_sum
  intro i _
  have hi : Continuous (fun v : Scores ι => v i) := (EuclideanSpace.proj i).continuous
  exact (hi.neg.max continuous_const).pow 2

theorem violation_zero (v : Scores ι) :
    violation v = 0 ↔ ∀ i, 0 ≤ v i := by
  constructor
  · intro hz i
    have hsum : 0 ≤ ∑ j, max (-v j) 0 ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have he := Real.sq_sqrt hsum
    unfold violation at hz
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
    have hi : max (-v i) 0 ^ 2 ≤ ∑ j, max (-v j) 0 ^ 2 :=
      Finset.single_le_sum (f := fun j => max (-v j) 0 ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h0 : max (-v i) 0 = 0 := by nlinarith
    linarith [le_max_left (-v i) (0 : ℝ)]
  · intro hv
    have h : ∀ i, max (-v i) 0 = 0 := fun i => max_eq_right (neg_nonpos.mpr (hv i))
    simp [violation, h]

theorem violation_le_norm (v z : Scores ι) (hz : ∀ i, 0 ≤ z i) :
    violation v ≤ ‖v - z‖ := by
  rw [violation, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  rw [PiLp.sub_apply, Real.norm_eq_abs]
  have hm : max (-v i) 0 ≤ |v i - z i| := by
    apply max_le _ (abs_nonneg _)
    linarith [neg_le_abs (v i - z i), hz i]
  exact pow_le_pow_left₀ (le_max_right _ _) hm 2

/-- Feasible set of the linearized inequalities at a fixed point. -/
def admissible (v : Scores ι) (J : E →L[ℝ] Scores ι) : Set E :=
  {d | ∀ i, 0 ≤ (v + J d) i}

def minimum (v : Scores ι) (J : E →L[ℝ] Scores ι) (d : E) : Prop :=
  d ∈ admissible v J ∧ ∀ z ∈ admissible v J, ‖d‖ ^ 2 / 2 ≤ ‖z‖ ^ 2 / 2

theorem closed_admissible (v : Scores ι) (J : E →L[ℝ] Scores ι) :
    IsClosed (admissible v J) := by
  rw [admissible, Set.setOf_forall]
  apply isClosed_iInter
  intro i
  have h : Continuous (fun d : E => (v + J d) i) :=
    (EuclideanSpace.proj i).continuous.comp (continuous_const.add J.continuous)
  exact isClosed_le continuous_const h

theorem convex_admissible (v : Scores ι) (J : E →L[ℝ] Scores ι) :
    Convex ℝ (admissible v J) := by
  intro d hd e he a b ha hb hab i
  have h1 := mul_nonneg ha (hd i)
  have h2 := mul_nonneg hb (he i)
  rw [map_add, map_smul, map_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
  have h3 := congrArg (fun t : ℝ => t * v i) hab
  dsimp only at h3
  linarith

theorem minimum_le {v : Scores ι} {J : E →L[ℝ] Scores ι} {d z : E}
    (hd : minimum v J d) (hz : z ∈ admissible v J) : ‖d‖ ≤ ‖z‖ := by
  nlinarith [hd.2 z hz, norm_nonneg z, norm_nonneg d]

theorem minimum_unique {v : Scores ι} {J : E →L[ℝ] Scores ι} {d e : E}
    (hd : minimum v J d) (he : minimum v J e) : d = e := by
  have havg : (1/2 : ℝ) • (d + e) ∈ admissible v J := by
    rw [smul_add]
    exact convex_admissible v J hd.1 he.1 (by norm_num) (by norm_num) (by norm_num)
  have h1 := hd.2 _ havg
  have h2 := he.2 _ havg
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)] at h1 h2
  have h3 := parallelogram_law_with_norm ℝ d e
  have h4 : ‖d - e‖ = 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp h4)

theorem minimum_exists [CompleteSpace E] (v : Scores ι) (J : E →L[ℝ] Scores ι)
    (ne : (admissible v J).Nonempty) : ∃! d, minimum v J d := by
  obtain ⟨d, hd, hp⟩ := exists_norm_eq_iInf_of_complete_convex ne
    (closed_admissible v J).isComplete (convex_admissible v J) (0 : E)
  have hm : minimum v J d := by
    refine ⟨hd, ?_⟩
    intro z hz
    have h : ‖(0:E) - d‖ ≤ ‖(0:E) - z‖ := by
      rw [hp]
      exact ciInf_le (f := fun w : admissible v J => ‖(0 : E) - (w : E)‖)
        ⟨0, Set.forall_mem_range.mpr (fun _ => norm_nonneg _)⟩ ⟨z, hz⟩
    simp only [zero_sub, norm_neg] at h
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (by norm_num)
  exact ⟨d, hm, fun _ h => minimum_unique h hm⟩

/-- Remainder estimate from the Lipschitz Jacobian on the segment. -/
theorem quadratic_remainder (g : E → Scores ι) (J : E → E →L[ℝ] Scores ι)
    (B : Set E) (conv : Convex ℝ B) (L : ℝ)
    (deriv : ∀ u ∈ B, HasFDerivAt g (J u) u)
    (lip : ∀ u ∈ B, ∀ v ∈ B, ‖J u - J v‖ ≤ L * ‖u - v‖)
    (x d : E) (hx : x ∈ B) (hy : x + d ∈ B) :
    ‖g (x + d) - (g x + J x d)‖ ≤ L * ‖d‖ ^ 2 / 2 := by
  let path : ℝ → E := fun t => x + t • d
  let f : ℝ → Scores ι := fun t => g (path t) - (g x + t • J x d)
  let fp : ℝ → Scores ι := fun t => J (path t) d - J x d
  let b : ℝ → ℝ := fun t => (L * ‖d‖ ^ 2 / 2) * t^2
  let bp : ℝ → ℝ := fun t => L * ‖d‖ ^ 2 * t
  have seg : ∀ t ∈ Icc (0:ℝ) 1, path t ∈ B := by
    intro t ht
    have h := conv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel (1:ℝ) t)
    simpa only [sub_smul, one_smul, smul_add, ← add_assoc, sub_add_cancel, path] using h
  have df : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (fp t) t := by
    intro t ht
    have v : HasDerivAt path d t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
    have w : HasDerivAt (fun s : ℝ => g x + s • J x d) (J x d) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (J x d)).const_add (g x)
    exact ((deriv _ (seg t ht)).comp_hasDerivAt t v).sub w
  have db : ∀ t, HasDerivAt b (bp t) t := by
    intro t
    have h := (hasDerivAt_pow 2 t).const_mul (L * ‖d‖ ^ 2 / 2)
    convert h using 1
    simp only [bp, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have bound : ∀ t ∈ Ico (0:ℝ) 1, ‖fp t‖ ≤ bp t := by
    intro t ht
    have h := (J (path t) - J x).le_of_opNorm_le
      (lip (path t) (seg t (Ico_subset_Icc_self ht)) x hx) d
    have hp : ‖path t - x‖ = t * ‖d‖ := by
      simp [path, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    rw [hp] at h
    change ‖(J (path t) - J x) d‖ ≤ L * ‖d‖ ^ 2 * t
    exact h.trans_eq (by ring)
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := f) (f' := fp) (B := b) (B' := bp) (a := 0) (b := 1)
    (fun t ht => (df t ht).continuousAt.continuousWithinAt)
    (fun t ht => (df t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [f, path, b]) db bound (x := 1) (by simp)
  simpa [f, path, b] using h

/-- The hypotheses on one fixed differentiable branch in Result 2. -/
structure LocalData (g : E → Scores ι) (J : E → E →L[ℝ] Scores ι)
    (x₀ : E) (R L κ : ℝ) : Prop where
  Lpos : 0 ≤ L
  kpos : 0 ≤ κ
  smooth : ∀ x ∈ closedBall x₀ R, HasFDerivAt g (J x) x
  lipschitz : ∀ x ∈ closedBall x₀ R, ∀ z ∈ closedBall x₀ R,
    ‖J x - J z‖ ≤ L * ‖x - z‖
  correctable : ∀ x ∈ closedBall x₀ R,
    ∃ d ∈ admissible (g x) (J x), ‖d‖ ≤ κ * violation (g x)
  small : (L * κ^2 / 2) * violation (g x₀) ≤ 1/2
  room : 2 * κ * violation (g x₀) < R

variable {g : E → Scores ι} {J : E → E →L[ℝ] Scores ι}
variable {x₀ : E} {R L κ : ℝ}

/-- The potential dist(x,x₀) + 2κ ε(x) pays for the next step *before* using
    the Jacobian at its endpoint. This avoids assuming that the iterates stay in the ball. -/
theorem one_step (h : LocalData g J x₀ R L κ) (x y : E) (hx : x ∈ closedBall x₀ R)
    (small : violation (g x) ≤ violation (g x₀))
    (budget : dist x x₀ + 2 * κ * violation (g x) ≤ 2 * κ * violation (g x₀))
    (hm : minimum (g x) (J x) (y - x)) :
    ‖y - x‖ ≤ κ * violation (g x) ∧
    violation (g y) ≤ (L * κ^2 / 2) * violation (g x)^2 ∧
    violation (g y) ≤ violation (g x) / 2 ∧
    dist y x₀ + 2 * κ * violation (g y) ≤ 2 * κ * violation (g x₀) := by
  obtain ⟨z, hz, hzsmall⟩ := h.correctable x hx
  have hd := (minimum_le hm hz).trans hzsmall
  have stepdist : dist y x₀ ≤ dist x x₀ + κ * violation (g x) := by
    have tri := dist_triangle y x x₀
    rw [dist_eq_norm y x] at tri
    linarith
  have hy : y ∈ closedBall x₀ R := mem_closedBall.mpr (by
    linarith [h.room, mul_nonneg h.kpos (violation_nonneg (g x))])
  have sum : x + (y - x) = y := by rw [add_comm, sub_add_cancel]
  have ht := quadratic_remainder g J _ (convex_closedBall x₀ R) L h.smooth h.lipschitz
    x (y - x) hx (by rw [sum]; exact hy)
  rw [sum] at ht
  have hq : violation (g y) ≤ (L * κ^2 / 2) * violation (g x)^2 := by
    calc
      _ ≤ ‖g y - (g x + J x (y - x))‖ := violation_le_norm _ _ hm.1
      _ ≤ L * ‖y - x‖ ^ 2 / 2 := ht
      _ ≤ L * (κ * violation (g x)) ^ 2 / 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) h.Lpos)
          (by norm_num)
      _ = _ := by ring
  have hc : 0 ≤ L * κ^2 / 2 :=
    div_nonneg (mul_nonneg h.Lpos (sq_nonneg _)) (by norm_num)
  have contraction := (mul_le_mul_of_nonneg_left small hc).trans h.small
  have half : violation (g y) ≤ violation (g x) / 2 := by
    linarith [mul_le_mul_of_nonneg_right contraction (violation_nonneg (g x))]
  refine ⟨hd, hq, half, ?_⟩
  linarith [mul_le_mul_of_nonneg_left half h.kpos]

/-- Conclusions for the entire trajectory, including a geometric distance bound. -/
structure Conclusion (g : E → Scores ι) (x₀ : E) (R L κ : ℝ) (X : ℕ → E) : Prop where
  inside : ∀ n, dist (X n) x₀ < R
  step_bound : ∀ n, ‖X (n+1) - X n‖ ≤ κ * violation (g (X n))
  quadratic : ∀ n, violation (g (X (n+1))) ≤ (L * κ^2 / 2) * violation (g (X n))^2
  geometric : ∀ n, violation (g (X n)) ≤ violation (g x₀) * (1/2)^n
  limit : ∃ z, Tendsto X atTop (𝓝 z) ∧ dist z x₀ ≤ 2 * κ * violation (g x₀) ∧
    dist z x₀ < R ∧ (∀ i, 0 ≤ g z i) ∧
    ∀ n, dist (X n) z ≤ 2 * κ * violation (g x₀) * (1/2)^n

variable [CompleteSpace E]

/-- The method need only be specified on the ball. In particular this theorem
    does not assume that the next point stays inside it. -/
theorem convergence_of_minimum (h : LocalData g J x₀ R L κ)
    (X : ℕ → E) (start : X 0 = x₀)
    (step : ∀ n, X n ∈ closedBall x₀ R → minimum (g (X n)) (J (X n)) (X (n+1) - X n)) :
    Conclusion g x₀ R L κ X := by
  have valid : ∀ n : ℕ, violation (g (X n)) ≤ violation (g x₀) ∧
      dist (X n) x₀ + 2 * κ * violation (g (X n)) ≤ 2 * κ * violation (g x₀) := by
    intro n
    induction n with
    | zero => simp [start]
    | succ n ih =>
      have hx : X n ∈ closedBall x₀ R := mem_closedBall.mpr (by
        linarith [ih.2, h.room, mul_nonneg h.kpos (violation_nonneg (g (X n)))])
      have a := one_step h (X n) (X (n+1)) hx ih.1 ih.2 (step n hx)
      exact ⟨by linarith [a.2.2.1, ih.1, violation_nonneg (g (X n))], a.2.2.2⟩
  have inside : ∀ n, dist (X n) x₀ < R := by
    intro n
    linarith [(valid n).2, h.room, mul_nonneg h.kpos (violation_nonneg (g (X n)))]
  have bounds := fun n : ℕ => one_step h (X n) (X (n+1)) (mem_closedBall.mpr (inside n).le)
    (valid n).1 (valid n).2 (step n (mem_closedBall.mpr (inside n).le))
  have geom : ∀ n, violation (g (X n)) ≤ violation (g x₀) * (1/2)^n := by
    intro n
    induction n with
    | zero => simp [start]
    | succ n ih =>
      rw [pow_succ]
      linarith [(bounds n).2.2.1]
  have inc : ∀ n, dist (X n) (X (n+1)) ≤ κ * violation (g x₀) * (1/2)^n := by
    intro n
    rw [dist_comm, dist_eq_norm, mul_assoc]
    exact (bounds n).1.trans (mul_le_mul_of_nonneg_left (geom n) h.kpos)
  have hhalf : (1/2 : ℝ) < 1 := by norm_num
  have cauchy := cauchySeq_of_le_geometric (1/2) _ hhalf inc
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete cauchy
  have tail : ∀ n, dist (X n) z ≤ 2 * κ * violation (g x₀) * (1/2)^n := by
    intro n
    apply (dist_le_of_le_geometric_of_tendsto (1/2) _ hhalf inc hz n).trans_eq
    ring
  have dz : dist z x₀ ≤ 2 * κ * violation (g x₀) := by
    rw [dist_comm]
    simpa only [start, pow_zero, mul_one] using tail 0
  have inz := dz.trans_lt h.room
  have hg := (h.smooth z (mem_closedBall.mpr inz.le)).continuousAt.tendsto.comp hz
  have ht : Tendsto (fun n => violation (g (X n))) atTop (𝓝 (violation (g z))) :=
    violation_continuous.continuousAt.tendsto.comp hg
  have hp : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hhalf
  have hp' : Tendsto (fun n : ℕ => violation (g x₀) * (1/2)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hp.const_mul (violation (g x₀))
  have ht0 : Tendsto (fun n => violation (g (X n))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp'
      (fun _ => violation_nonneg _) geom
  have ok := (violation_zero (g z)).mp (tendsto_nhds_unique ht ht0)
  exact ⟨inside, fun n => (bounds n).1, fun n => (bounds n).2.1, geom,
    z, hz, dz, inz, ok, tail⟩

/-- Equation (3.3) is well-defined and convergent under the stated local hypotheses. -/
theorem minimum_iteration (h : LocalData g J x₀ R L κ) :
    ∃ X : ℕ → E, X 0 = x₀ ∧
      (∀ n, minimum (g (X n)) (J (X n)) (X (n+1) - X n)) ∧
      Conclusion g x₀ R L κ X := by
  classical
  have exist : ∀ x ∈ closedBall x₀ R, ∃ d, minimum (g x) (J x) d := by
    intro x hx
    obtain ⟨z, hz, _⟩ := h.correctable x hx
    exact (minimum_exists _ _ ⟨z, hz⟩).exists
  let move : E → E := fun x =>
    if hh : x ∈ closedBall x₀ R then Classical.choose (exist x hh) else 0
  let X : ℕ → E := Nat.rec x₀ (fun _ x => x + move x)
  have rule : ∀ n, X n ∈ closedBall x₀ R →
      minimum (g (X n)) (J (X n)) (X (n+1) - X n) := by
    intro n hn
    change minimum _ _ (X n + move (X n) - X n)
    rw [add_sub_cancel_left, show move (X n) = _ from dif_pos hn]
    exact Classical.choose_spec (exist (X n) hn)
  have conclusion := convergence_of_minimum h X rfl rule
  exact ⟨X, rfl, fun n => rule n (mem_closedBall.mpr (conclusion.inside n).le), conclusion⟩

end RC.Convergence
