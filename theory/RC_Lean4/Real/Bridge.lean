import RealGaussian
import Trajectory
import Mathlib.Data.Fintype.Option

/-!
Identification of the k+1 bipolar compiler with the real-valued equations.
The functions agree on arbitrary real input states for a one-hot symbol, not
only on visited or encoded states. A separate realization result instantiates
the identity along an arbitrarily long run.
-/
set_option autoImplicit false
noncomputable section
namespace RC.Bridge
open RC.RealGaussian RC.Trajectory
variable {A S Y : Type}

theorem clip_eq (x : ℝ) : clipR x = clip x := by
  rw [clipR, clip, max_min_distrib_left, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]

variable [DecidableEq S] [Fintype S]

theorem nodes_univ (L : List S) (all : ∀ s, s ∈ L) :
    (Physical.nodes L).toFinset = Finset.univ := by
  ext i
  rw [List.mem_toFinset]
  exact iff_of_true (Physical.nodes_complete L all i) (Finset.mem_univ i)

theorem node_count (L : List S) (nd : L.Nodup) (all : ∀ s, s ∈ L) :
    Fintype.card (Option S) = L.length + 1 := by
  rw [← Finset.card_univ, ← nodes_univ L all,
      List.toFinset_card_of_nodup (Physical.nodes_nodup L nd), Physical.nodes_length]

theorem dot_eq (L : List S) (nd : L.Nodup) (all : ∀ s, s ∈ L) (v h : RVec S) :
    dotR L v h = ∑ i, v i * h i := by
  rw [dotR, ← List.sum_toFinset _ (Physical.nodes_nodup L nd), nodes_univ L all]

theorem distance_eq (L : List S) (nd : L.Nodup) (all : ∀ s, s ∈ L) (h u : RVec S) :
    distSq L h u = ∑ i, (h i - u i)^2 := by
  rw [distSq, ← List.sum_toFinset _ (Physical.nodes_nodup L nd), nodes_univ L all]

/-- W=2I, with a real-valued cast of each compiled row. -/
def base (i : Option S) : RVec S := realVec (Physical.W i)

/-- The modulation in (2.2) is the compiled symbol matrix minus W. -/
def modMatrix (L : List S) (δ : S → A → S) (a : A) (i : Option S) : RVec S :=
  realVec (Physical.D L δ a i)

variable [DecidableEq A] [Fintype A]

def symbol (a b : A) : ℝ := if b = a then 1 else 0

/-- Evaluate (2.1) and (2.2) with E=0. The coordinate sum can be taken
over any duplicate-free complete enumeration of physical coordinates. -/
theorem drive_eq (L : List S) (nd : L.Nodup) (all : ∀ s, s ∈ L)
    (δ : S → A → S) (h : RVec S) (a : A) (i : Option S) :
    drive base (fun _ _ => 0) (modMatrix L δ) (symbol a) h i = driveR L δ h a i := by
  rw [driveR, dot_eq L nd all, dot_eq L nd all]
  simp [drive, mv, receive, symbol, mul_ite, base, modMatrix]

/-- Exactly the real recurrence, with an optional additive error before clipping. -/
def perturbed (L : List S) (δ : S → A → S) (h : RVec S) (p : A × RVec S) : RVec S :=
  fun i => clip (drive base (fun _ _ => 0) (modMatrix L δ) (symbol p.1) h i + p.2 i)

def step (L : List S) (δ : S → A → S) (h : RVec S) (a : A) : RVec S :=
  fun i => clip (drive base (fun _ _ => 0) (modMatrix L δ) (symbol a) h i)

theorem perturbed_eq (L : List S) (nd : L.Nodup) (all : ∀ s, s ∈ L) (δ : S → A → S) :
    perturbed L δ = noisy L δ := by
  funext h p i
  rw [perturbed, noisy, drive_eq L nd all, clip_eq]

theorem step_eq (L : List S) (nd : L.Nodup) (all : ∀ s, s ∈ L)
    (δ : S → A → S) (h : RVec S) (a : A) :
    step L δ h a = noisy L δ h (a, fun _ => 0) := by
  rw [← perturbed_eq L nd all]
  funext i
  simp [step, perturbed]

theorem step_encoded (L : List S) (nd : L.Nodup) (all : ∀ s, s ∈ L)
    (δ : S → A → S) (s : S) (a : A) :
    step L δ (realVec (Physical.phi s)) a = realVec (Physical.phi (δ s a)) := by
  rw [step_eq L nd all]
  exact noisy_step L nd δ s (all s) (a, fun _ => 0) (by intro i; simp)

theorem run_encoded (L : List S) (nd : L.Nodup) (all : ∀ s, s ∈ L)
    (δ : S → A → S) (s : S) (w : List A) :
    run (step L δ) (realVec (Physical.phi s)) w = realVec (Physical.phi (run δ s w)) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => rw [run_cons, step_encoded L nd all, ih, run_cons]

theorem perturbed_run (L : List S) (nd : L.Nodup) (all : ∀ s, s ∈ L)
    (δ : S → A → S) (s : S) (w : List (A × RVec S))
    (bound : ∀ p ∈ w, ∀ i, |p.2 i| < 1) :
    run (perturbed L δ) (realVec (Physical.phi s)) w =
      realVec (Physical.phi (run δ s (w.map Prod.fst))) := by
  rw [perturbed_eq L nd all]
  exact real_noise L nd all δ s w bound

theorem gaussian_realization [DecidableEq Y] (M : Machine A Y S)
    (L : List S) (nd : L.Nodup) (all : ∀ s, s ∈ L)
    (σ : ℝ) (hσ : 0 < σ) (w : List (A × RVec S))
    (bound : ∀ p ∈ w, ∀ i, |p.2 i| < 1) (y : Y) (diff : y ≠ M.eval (w.map Prod.fst)) :
    let h := run (perturbed L M.step) (realVec (Physical.phi M.root)) w
    gaussian L σ h (Physical.readout L M.out y) <
      gaussian L σ h (Physical.readout L M.out (M.eval (w.map Prod.fst))) := by
  rw [perturbed_eq L nd all]
  exact real_gaussian_realization M L nd all σ hσ w bound y diff

end RC.Bridge
