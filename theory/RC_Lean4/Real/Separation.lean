import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Main result 2, equation (4.1). A compact linear image is separated
from a translated positive orthant. The separating functional is derived
by Hahn–Banach, then expanded in coordinates and normalized. -/
set_option autoImplicit false

noncomputable section
namespace RC.Separation
open Set

variable {ι κ E : Type} [Fintype ι]

/-- Real coordinate pairing. -/
def pair (p x : ι → ℝ) : ℝ := ∑ i, p i * x i

/-- The support function, defined by its actual supremum. -/
def support (D : Set E) (v : E → ℝ) : ℝ := sSup (v '' D)

/-- The simplex condition is exactly nonnegativity and unit ℓ¹ norm. -/
theorem simplex_iff (p : ι → ℝ) :
    p ∈ stdSimplex ℝ ι ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, |p i| = 1 := by
  constructor
  · rintro ⟨hp,hs⟩
    exact ⟨hp, by simpa only [fun i => abs_of_nonneg (hp i)] using hs⟩
  · rintro ⟨hp,hs⟩
    exact ⟨hp, by simpa only [fun i => abs_of_nonneg (hp i)] using hs⟩

theorem dual_coordinates [DecidableEq ι] (f : (ι → ℝ) →L[ℝ] ℝ) (x : ι → ℝ) :
    pair (fun i => f (Pi.single i 1)) x = f x := by
  calc
    _ = ∑ i, f (Pi.single i (x i)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi : (Pi.single i (x i) : ι → ℝ) = x i • (Pi.single i 1 : ι → ℝ) := by
        simpa only [smul_eq_mul, mul_one] using Pi.single_smul' i (x i) (1 : ℝ)
      rw [hi, map_smul, smul_eq_mul, mul_comm]
    _ = f x := by rw [← map_sum, Finset.univ_sum_single]

omit [Fintype ι] in
/-- A functional bounded below on b + ℝ₊ᵐ cannot decrease on a nonnegative
ray. Otherwise one finite point of the ray already violates the bound. -/
theorem ray_nonnegative (f : (ι → ℝ) →L[ℝ] ℝ) (b : ι → ℝ) (v : ℝ)
    (h : ∀ y ∈ Ici b, v < f y) (x : ι → ℝ) (hx : 0 ≤ x) :
    0 ≤ f x := by
  by_contra! hn
  have hp : 0 < -f x := neg_pos.mpr hn
  let t := (f b - v) / (-f x)
  have ht : 0 < t := div_pos (sub_pos.mpr (h b (Set.mem_Ici.mpr le_rfl))) hp
  have hm : t * (-f x) = f b - v := div_mul_cancel₀ _ hp.ne'
  have hb : b + t • x ∈ Ici b := by
    intro i
    exact le_add_of_nonneg_right (mul_nonneg ht.le (hx i))
  have hy := h _ hb
  rw [map_add, map_smul, smul_eq_mul] at hy
  rw [mul_neg] at hm
  linarith

/-- Coordinates and a strictly positive normalizing factor are obtained
from the separator. Neither signs nor a normalization are assumed. -/
theorem normalized_multiplier (f : (ι → ℝ) →L[ℝ] ℝ) (b : ι → ℝ)
    (v : ℝ) (hv : 0 < v) (h : ∀ y ∈ Ici b, v < f y) :
    ∃ p ∈ stdSimplex ℝ ι, ∃ c : ℝ, 0 < c ∧ ∀ x, pair p x = c * f x := by
  classical
  let l : ι → ℝ := fun i => f (Pi.single i 1)
  have hc : ∀ x, pair l x = f x := dual_coordinates f
  have hl : ∀ i, 0 ≤ l i := by
    intro i
    exact ray_nonnegative f b v h _ (single_mem_stdSimplex ℝ i).1
  let m := ∑ i, l i
  have hm : 0 < m := by
    by_contra! hn
    have hz : ∀ i, l i = 0 := by
      intro i
      exact le_antisymm ((Finset.single_le_sum (f := l) (fun j _ => hl j)
        (Finset.mem_univ i)).trans hn) (hl i)
    have hzero := hc b
    simp [pair,hz] at hzero
    exact (hv.trans (h b (Set.mem_Ici.mpr le_rfl))).ne hzero
  refine ⟨fun i => m⁻¹ * l i, ⟨fun i => mul_nonneg (inv_pos.mpr hm).le (hl i), ?_⟩,
    m⁻¹, inv_pos.mpr hm, ?_⟩
  · rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hm.ne'
  · intro x
    rw [← hc x]
    simp only [pair, Finset.mul_sum, mul_assoc]

section Space
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pull a multiplier back by the transpose of J, as a scalar function of d. -/
def pull (J : E →L[ℝ] (ι → ℝ)) (p : ι → ℝ) (d : E) : ℝ :=
  pair p (J d)

def gap (D : Set E) (J : E →L[ℝ] (ι → ℝ)) (b p : ι → ℝ) : ℝ :=
  pair p b - support D (pull J p)

def maximumGap (D : Set E) (J : E →L[ℝ] (ι → ℝ)) (b : ι → ℝ) : ℝ :=
  sSup (gap D J b '' stdSimplex ℝ ι)

variable {D : Set E}

theorem pull_continuous (J : E →L[ℝ] (ι → ℝ)) (p : ι → ℝ) :
    Continuous (pull J p) := by
  unfold pull pair
  exact continuous_finset_sum _ (fun i _ =>
    continuous_const.mul ((continuous_apply i).comp J.continuous))

theorem support_attained (hD : IsCompact D) (h0 : 0 ∈ D)
    (J : E →L[ℝ] (ι → ℝ)) (p : ι → ℝ) :
    ∃ d ∈ D, support D (pull J p) = pair p (J d) ∧
      ∀ x ∈ D, pair p (J x) ≤ pair p (J d) :=
  hD.exists_sSup_image_eq_and_ge ⟨0,h0⟩ (pull_continuous J p).continuousOn

theorem gap_continuous (hD : IsCompact D) (J : E →L[ℝ] (ι → ℝ))
    (b : ι → ℝ) : Continuous (gap D J b) := by
  have hs : Continuous fun p => support D (pull J p) := by
    apply hD.continuous_sSup (f := pull J)
    change Continuous (fun x : (ι → ℝ) × E => ∑ i, x.1 i * J x.2 i)
    exact continuous_finset_sum _ (fun i _ =>
      ((continuous_apply i).comp continuous_fst).mul
        ((continuous_apply i).comp (J.continuous.comp continuous_snd)))
  exact (continuous_finset_sum _ (fun i _ =>
    (continuous_apply i).mul (continuous_const (y := b i)))).sub hs

/-- The displayed outer maximum exists if at least one constraint row
is present. No maximum over an empty simplex is postulated. -/
theorem maximum_attained [Nonempty ι] (hD : IsCompact D)
    (J : E →L[ℝ] (ι → ℝ)) (b : ι → ℝ) :
    ∃ p ∈ stdSimplex ℝ ι, maximumGap D J b = gap D J b p ∧
      ∀ q ∈ stdSimplex ℝ ι, gap D J b q ≤ gap D J b p := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (isCompact_stdSimplex ι).exists_sSup_image_eq_and_ge
    ⟨_,single_mem_stdSimplex ℝ i⟩ (gap_continuous hD J b).continuousOn

/-- If no common increment exists, the two convex sets are disjoint.
Strict separation, positive-ray testing and normalization give a legal
dual certificate with a strictly positive gap. -/
theorem strict_certificate (hD : IsCompact D) (hcv : Convex ℝ D) (h0 : 0 ∈ D)
    (J : E →L[ℝ] (ι → ℝ)) (b : ι → ℝ)
    (bad : ¬ ∃ d ∈ D, b ≤ J d) :
    ∃ p ∈ stdSimplex ℝ ι, 0 < gap D J b p := by
  have hd : Disjoint (J '' D) (Ici b) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨d,hd,rfl⟩ hb
    exact bad ⟨d,hd,hb⟩
  have hJ : Convex ℝ (J '' D) := hcv.linear_image J.toLinearMap
  have ho : Convex ℝ (Ici b) := convex_Ici b
  obtain ⟨f,u,v,hf,huv,hb⟩ := geometric_hahn_banach_compact_closed
    hJ (hD.image J.continuous) ho isClosed_Ici hd
  have hv : 0 < v := by
    have hu := hf (J 0) (Set.mem_image_of_mem J h0)
    rw [map_zero,map_zero] at hu
    exact hu.trans huv
  obtain ⟨p,hp,c,hc,hrep⟩ := normalized_multiplier f b v hv hb
  refine ⟨p,hp,?_⟩
  obtain ⟨d,hd',he,_⟩ := support_attained hD h0 J p
  rw [gap,he,hrep,hrep,sub_pos]
  exact mul_lt_mul_of_pos_left
    ((hf (J d) (Set.mem_image_of_mem J hd')).trans (huv.trans (hb b (Set.mem_Ici.mpr le_rfl)))) hc

theorem all_gaps_iff (hD : IsCompact D) (hcv : Convex ℝ D) (h0 : 0 ∈ D)
    (J : E →L[ℝ] (ι → ℝ)) (b : ι → ℝ) :
    (∀ p ∈ stdSimplex ℝ ι, gap D J b p ≤ 0) ↔ ∃ d ∈ D, b ≤ J d := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨p,hp,hpos⟩ := strict_certificate hD hcv h0 J b hn
    exact hpos.not_le (h p hp)
  · rintro ⟨d,hd,hb⟩ p hp
    obtain ⟨x,_,he,hle⟩ := support_attained hD h0 J p
    rw [gap,he,sub_nonpos]
    exact (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i) (hp.1 i))).trans
      (hle d hd)

/-- Exact maximum form of the primal-dual equivalence. -/
theorem maximum_iff [Nonempty ι] (hD : IsCompact D) (hcv : Convex ℝ D)
    (h0 : 0 ∈ D) (J : E →L[ℝ] (ι → ℝ)) (b : ι → ℝ) :
    maximumGap D J b ≤ 0 ↔ ∃ d ∈ D, b ≤ J d := by
  obtain ⟨p,hp,he,hle⟩ := maximum_attained hD J b
  rw [he, ← all_gaps_iff hD hcv h0 J b]
  exact ⟨fun h q hq => (hle q hq).trans h, fun h => h p hp⟩

/-- Equation (4.1), for the actual right-hand side -g(θ)+e. -/
theorem equation_4_1 [Nonempty ι] (hD : IsCompact D) (hcv : Convex ℝ D)
    (h0 : 0 ∈ D) (J : E →L[ℝ] (ι → ℝ)) (g : E → ι → ℝ) (θ : E) (e : ι → ℝ) :
    maximumGap D J (-g θ + e) ≤ 0 ↔
      ∃ d ∈ D, ∀ i, 0 ≤ g θ i + J d i - e i := by
  rw [maximum_iff hD hcv h0]
  refine exists_congr fun d => and_congr_right fun _ => ?_
  constructor
  · intro h i
    have hi : -g θ i + e i ≤ J d i := h i
    linarith
  · intro h i
    change -g θ i + e i ≤ J d i
    linarith [h i]

omit [Fintype ι] in
theorem feasible_of_remainder (J : E →L[ℝ] (ι → ℝ)) (g : E → ι → ℝ)
    (θ d : E) (e : ι → ℝ)
    (rem : ∀ i, |g (θ + d) i - g θ i - J d i| ≤ e i)
    (linear : ∀ i, 0 ≤ g θ i + J d i - e i) :
    ∀ i, 0 ≤ g (θ + d) i := by
  intro i
  linarith [(abs_le.mp (rem i)).1,linear i]

/-- The dual test supplies a single common increment for all actual rows.
The remainder bounds are the only link needed to the nonlinear response. -/
theorem true_feasible [Nonempty ι] (hD : IsCompact D) (hcv : Convex ℝ D)
    (h0 : 0 ∈ D) (J : E →L[ℝ] (ι → ℝ)) (g : E → ι → ℝ) (θ : E) (e : ι → ℝ)
    (rem : ∀ d ∈ D, ∀ i, |g (θ + d) i - g θ i - J d i| ≤ e i)
    (test : maximumGap D J (-g θ + e) ≤ 0) :
    ∃ d ∈ D, (∀ i, 0 ≤ g θ i + J d i - e i) ∧ (∀ i, 0 ≤ g (θ + d) i) := by
  obtain ⟨d,hd,hl⟩ := (equation_4_1 hD hcv h0 J g θ e).mp test
  exact ⟨d,hd,hl,feasible_of_remainder J g θ d e (rem d hd) hl⟩

/-- A full trajectory with fixed entry state, branch and parameter.
The state type can include delay buffers and feedback context. -/
def rollout {H : Type} (entry : H) (step : E → ℕ → H → H) (θ : E) : ℕ → H
  | 0 => entry
  | t + 1 => step θ t (rollout entry step θ t)

/-- The witness obeys the original recurrence, not just the linear rows. -/
theorem trajectory_feasible [Nonempty ι] {H : Type} (entry : H)
    (step : E → ℕ → H → H) (read : E → (ℕ → H) → ι → ℝ)
    (hD : IsCompact D) (hcv : Convex ℝ D) (h0 : 0 ∈ D)
    (J : E →L[ℝ] (ι → ℝ)) (θ : E) (e : ι → ℝ) :
    let g := fun x => read x (rollout entry step x)
    (∀ d ∈ D, ∀ i, |g (θ + d) i - g θ i - J d i| ≤ e i) →
    maximumGap D J (-g θ + e) ≤ 0 →
    ∃ d ∈ D, ∃ x : ℕ → H, x 0 = entry ∧
      (∀ t, x (t+1) = step (θ + d) t (x t)) ∧ (∀ i, 0 ≤ read (θ + d) x i) := by
  intro g rem test
  obtain ⟨d,hd,_,hf⟩ := true_feasible hD hcv h0 J g θ e rem test
  exact ⟨d,hd,rollout entry step (θ + d),rfl,fun _ => rfl,hf⟩

end Space

section Matrix
variable [Fintype κ]

/-- Entries B i j denote row i and column j of the Jacobian. -/
def matrixMap (B : ι → κ → ℝ) : (κ → ℝ) →L[ℝ] (ι → ℝ) where
  toFun d i := ∑ j, B i j * d j
  map_add' := by
    intro d d'
    funext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a d
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  cont := by
    apply continuous_pi
    intro i
    exact continuous_finset_sum _ (fun j _ =>
      continuous_const.mul (continuous_apply j))

def transposeMul (B : ι → κ → ℝ) (p : ι → ℝ) : κ → ℝ :=
  fun j => ∑ i, B i j * p i

/-- The functional used above is literally the transpose pairing. -/
theorem pull_matrix (B : ι → κ → ℝ) (p : ι → ℝ) :
    pull (matrixMap B) p = pair (transposeMul B p) := by
  funext d
  change (∑ i, p i * ∑ j, B i j * d j) = ∑ j, (∑ i, B i j * p i) * d j
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Fully expanded finite-coordinate version of (4.1). -/
theorem matrix_equation_4_1 [Nonempty ι] {D : Set (κ → ℝ)}
    (hD : IsCompact D) (hcv : Convex ℝ D) (h0 : 0 ∈ D)
    (B : ι → κ → ℝ) (g : (κ → ℝ) → ι → ℝ) (θ : κ → ℝ) (e : ι → ℝ) :
    sSup ((fun p => pair p (-g θ + e) - support D (pair (transposeMul B p))) ''
       {p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, |p i| = 1}) ≤ 0 ↔
    ∃ d ∈ D, ∀ i, 0 ≤ g θ i + (∑ j, B i j * d j) - e i := by
  have he : {p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, |p i| = 1} = stdSimplex ℝ ι :=
    Set.ext fun _ => (simplex_iff _).symm
  rw [he]
  have ht := equation_4_1 hD hcv h0 (matrixMap B) g θ e
  unfold maximumGap gap at ht
  simp only [pull_matrix] at ht
  exact ht

end Matrix

end RC.Separation
end
