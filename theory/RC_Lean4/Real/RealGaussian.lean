import RC.Physical
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A real-valued companion to RC.Physical for Lean / mathlib v4.19.0.
    No approximation is used. All coordinate sums run over the same enumeration
    of the k+1 physical nodes as in the integer compiler. -/
set_option autoImplicit false

noncomputable section

namespace RC.RealGaussian
open RC.Physical
open scoped NNReal
variable {A Y S J : Type}

abbrev RVec (S : Type) := Option S → ℝ

def realVec (v : Vec S) : RVec S := fun j => (v j : ℝ)

def dotR (L : List S) (v h : RVec S) : ℝ :=
  ((nodes L).map (fun i => v i * h i)).sum

theorem cast_sumZ (L : List S) (f : S → Int) :
    (sumZ L f : ℝ) = (L.map (fun i => (f i : ℝ))).sum := by
  induction L with
  | nil => simp [sumZ]
  | cons i tail ih =>
    change ((f i + sumZ tail f : Int) : ℝ) = _
    rw [Int.cast_add, ih]
    simp

theorem cast_dot (L : List S) (v h : Vec S) :
    dotR L (realVec v) (realVec h) = (dot L v h : ℝ) := by
  simp [dotR, realVec, nodes, dot, cast_sumZ, Function.comp_def]

def radius (L : List S) (v : Vec S) : ℝ := Real.sqrt (normSq L v : ℝ)

def center (L : List S) (v : Vec S) : RVec S :=
  fun i => (v i : ℝ) / radius L v

def distSq (L : List S) (h u : RVec S) : ℝ :=
  ((nodes L).map (fun i => (h i - u i)^2)).sum

def gaussian (L : List S) (σ : ℝ) (h : RVec S) (v : Vec S) : ℝ :=
  Real.exp (-distSq L h (center L v) / (2 * σ^2))

private theorem expand_dist (I : List (Option S)) (h v : RVec S) (r : ℝ) :
    (I.map (fun i => (h i - v i / r)^2)).sum =
    (I.map (fun i => h i * h i)).sum +
    (I.map (fun i => v i * v i)).sum / r^2 -
    2 * (I.map (fun i => v i * h i)).sum / r := by
  induction I with
  | nil => simp
  | cons i tail ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem expand_norm (I : List (Option S)) (v : RVec S) (r : ℝ) :
    (I.map (fun i => (v i / r) * (v i / r))).sum =
    (I.map (fun i => v i * v i)).sum / r^2 := by
  induction I with
  | nil => simp
  | cons i tail ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem radius_pos (L : List S) (v : Vec S) (hv : 0 < normSq L v) :
    0 < radius L v := by
  exact Real.sqrt_pos_of_pos (by exact_mod_cast hv)

theorem unit_center (L : List S) (v : Vec S) (hv : 0 < normSq L v) :
    dotR L (center L v) (center L v) = 1 := by
  have pos : 0 < (normSq L v : ℝ) := by exact_mod_cast hv
  have e : dotR L (center L v) (center L v) =
      dotR L (realVec v) (realVec v) / (radius L v)^2 :=
    expand_norm (nodes L) (realVec v) (radius L v)
  rw [e, cast_dot, radius, Real.sq_sqrt pos.le]
  exact div_self (ne_of_gt pos)

theorem squared_distance (L : List S) (h v : Vec S) (hv : 0 < normSq L v) :
    distSq L (realVec h) (center L v) =
    (normSq L h : ℝ) + 1 - 2 * (dot L v h : ℝ) / radius L v := by
  have pos : 0 < (normSq L v : ℝ) := by exact_mod_cast hv
  have e : distSq L (realVec h) (center L v) =
      dotR L (realVec h) (realVec h) +
      dotR L (realVec v) (realVec v) / (radius L v)^2 -
      2 * dotR L (realVec v) (realVec h) / radius L v :=
    expand_dist (nodes L) (realVec h) (realVec v) (radius L v)
  rw [e, cast_dot, cast_dot, cast_dot]
  have hd : (radius L v)^2 = (normSq L v : ℝ) := Real.sq_sqrt pos.le
  rw [hd]
  have hn : (dot L v v : ℝ) / (normSq L v : ℝ) = 1 := div_self (ne_of_gt pos)
  rw [hn]
  rfl

section Implementation
variable [DecidableEq S]

def clipR (x : ℝ) : ℝ := max (-1) (min 1 x)

def driveR (L : List S) (δ : S → A → S) (h : RVec S) (a : A) (i : Option S) : ℝ :=
  dotR L (realVec (W i)) h + dotR L (realVec (D L δ a i)) h

def noisy (L : List S) (δ : S → A → S) (h : RVec S) (p : A × RVec S) : RVec S :=
  fun i => clipR (driveR L δ h p.1 i + p.2 i)

theorem drive_exact (L : List S) (nd : L.Nodup) (δ : S → A → S)
    (s : S) (hs : s ∈ L) (a : A) (i : Option S) :
    driveR L δ (realVec (phi s)) a i = 2 * realVec (phi (δ s a)) i := by
  unfold driveR
  rw [cast_dot, cast_dot, ← Int.cast_add]
  change (drive L δ a (phi s) i : ℝ) = _
  rw [drive_phi L nd δ s hs]
  simp [realVec]

theorem noisy_step (L : List S) (nd : L.Nodup) (δ : S → A → S)
    (s : S) (hs : s ∈ L) (p : A × RVec S) (bound : ∀ i, |p.2 i| < 1) :
    noisy L δ (realVec (phi s)) p = realVec (phi (δ s p.1)) := by
  funext i
  have ⟨lo, hi⟩ := abs_lt.mp (bound i)
  unfold noisy clipR
  rw [drive_exact L nd δ s hs]
  rcases bipolar (δ s p.1) i with pos | neg
  · simp only [realVec, pos, Int.cast_one]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  · simp only [realVec, neg, Int.cast_neg, Int.cast_one]
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem real_noise (L : List S) (nd : L.Nodup) (all : ∀ s, s ∈ L)
    (δ : S → A → S) (s : S) (w : List (A × RVec S))
    (bound : ∀ p ∈ w, ∀ i, |p.2 i| < 1) :
    run (noisy L δ) (realVec (phi s)) w =
      realVec (phi (run δ s (w.map Prod.fst))) := by
  induction w generalizing s with
  | nil => rfl
  | cons p tail ih =>
    rw [run_cons, noisy_step L nd δ s (all s) p (bound p (List.Mem.head _)),
      List.map_cons, run_cons]
    exact ih _ (fun q hq => bound q (List.Mem.tail _ hq))

variable [DecidableEq Y]

theorem gaussian_winner (L : List S) (nd : L.Nodup) (s : S) (hs : s ∈ L)
    (o : S → Y) (y : Y) (diff : y ≠ o s) (σ : ℝ) (hσ : 0 < σ) :
    gaussian L σ (realVec (phi s)) (readout L o y) <
    gaussian L σ (realVec (phi s)) (readout L o (o s)) := by
  have hp := readout_nonzero L o (o s)
  have hq := readout_nonzero L o y
  have scale : 0 < 2 * σ^2 := mul_pos (by norm_num) (pow_pos hσ _)
  apply Real.exp_lt_exp.mpr
  apply (div_lt_div_iff_of_pos_right scale).mpr
  apply neg_lt_neg
  rw [squared_distance L _ _ hp, squared_distance L _ _ hq,
      readout_phi L nd _ s hs, readout_phi L nd _ s hs,
      if_pos rfl, if_neg (Ne.symm diff)]
  have left : 0 < (2 : ℝ) / radius L (readout L o (o s)) :=
    div_pos (by norm_num) (radius_pos _ _ hp)
  have right : 0 < (2 : ℝ) / radius L (readout L o y) :=
    div_pos (by norm_num) (radius_pos _ _ hq)
  simp only [Int.cast_one, Int.cast_neg, mul_one, mul_neg, neg_div]
  linarith

theorem real_gaussian_realization (M : Machine A Y S) (L : List S)
    (nd : L.Nodup) (all : ∀ s, s ∈ L) (σ : ℝ) (hσ : 0 < σ)
    (w : List (A × RVec S)) (bound : ∀ p ∈ w, ∀ i, |p.2 i| < 1)
    (y : Y) (diff : y ≠ M.eval (w.map Prod.fst)) :
    let h := run (noisy L M.step) (realVec (phi M.root)) w
    gaussian L σ h (readout L M.out y) <
    gaussian L σ h (readout L M.out (M.eval (w.map Prod.fst))) := by
  dsimp only
  rw [real_noise L nd all M.step M.root w bound]
  exact gaussian_winner L nd _ (all _) M.out y diff σ hσ

end Implementation

def realCone : Simplex.Nonnegative ℝ≥0 where
  zero_add := zero_add
  add_zero := add_zero
  one_ne_zero := one_ne_zero
  no_cancel := by
    intro x y h
    exact (add_eq_zero_iff_of_nonneg (zero_le x) (zero_le y)).mp h

theorem real_simplex [DecidableEq S] [DecidableEq Y] (M : Machine A Y S)
    (L : List S) (nd : L.Nodup) (all : ∀ s, s ∈ L)
    (allowed : S → Prop) (suffix : J → List A) (goal : J → Y) (w : S → ℝ≥0) :
    Simplex.feasible L allowed (fun j s => M.resp s (suffix j)) goal w ↔
    Simplex.hull L (fun s => allowed s ∧ ∀ j, M.resp s (suffix j) = goal j) w :=
  Simplex.simplex_machine realCone M L nd all allowed suffix goal w

end RC.RealGaussian
