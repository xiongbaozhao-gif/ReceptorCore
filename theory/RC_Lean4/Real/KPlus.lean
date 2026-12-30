import RC.Core
import Trajectory
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Fintype.Sum

/-!
The alternative k+C realization after (4.10). The physical coordinates
are a disjoint union of state and output coordinates. Every symbol is an
explicit input. The upper and lower blocks are driven synchronously by the
same old state. A zero input is not used as a symbol in this construction.
-/
set_option autoImplicit false
noncomputable section
namespace RC.KPlus
open RC.Trajectory

variable {S Y A I : Type}

abbrev Node (S Y : Type) := S ⊕ Y
abbrev Vec (S Y : Type) := Node S Y → ℝ

theorem node_count (S Y : Type) [Fintype S] [Fintype Y] :
    Fintype.card (Node S Y) = Fintype.card S + Fintype.card Y :=
  Fintype.card_sum

def hot [DecidableEq I] (i j : I) : ℝ := if j = i then 1 else 0

/-- A physical class detector uses only its own output coordinate, center 1,
variance σ² and zero bias. -/
def squareError (h : Vec S Y) (y : Y) : ℝ := (h (.inr y) - 1)^2

def activation (σ : ℝ) (h : Vec S Y) (y : Y) : ℝ :=
  Real.exp (-squareError h y / (2 * σ^2))

theorem select_symbol [Fintype I] [Fintype A] [DecidableEq A]
    (B : A → I → I → ℝ) (a : A) (h : I → ℝ) (i : I) :
    drive (fun _ _ => 0) (fun _ _ => 0) B (hot a) h i = mv (B a) h i := by
  simp [drive, receive, mv, hot, mul_ite]

variable [DecidableEq S] [DecidableEq Y] (M : Machine A Y S)

/-- Simultaneous one-hot encoding of the current state and its output. -/
def phi (s : S) : Vec S Y
  | .inl r => hot s r
  | .inr y => hot (M.out s) y

/-- Column j on a state input encodes both the successor and its label.
Every column for a previous output is identically zero. -/
def B (a : A) (i : Node S Y) : Node S Y → ℝ
  | .inl s => phi M (M.step s a) i
  | .inr _ => 0

theorem bit (s : S) (i : Node S Y) : phi M s i = 0 ∨ phi M s i = 1 := by
  cases i <;> simp only [phi, hot] <;> split <;> simp

theorem phi_clip (s : S) (i : Node S Y) : clip (phi M s i) = phi M s i := by
  rcases bit M s i with he|he <;> rw [he] <;> apply clip_fixed <;> norm_num

variable [Fintype S] [Fintype Y]

/-- Even arbitrary previous output coordinates cannot affect this step. -/
theorem block_product (a : A) (h : Vec S Y) (s : S)
    (aligned : ∀ r, h (.inl r) = hot s r) (i : Node S Y) :
    mv (B M a) h i = phi M (M.step s a) i := by
  rw [mv, Fintype.sum_sum_type]
  simp [B, aligned, hot, mul_ite]

variable [Fintype A] [DecidableEq A]

/-- The update uses precisely the preactivation and clip of (2.1) and
(2.2), with W=0, E=0 and the full symbol-dependent matrices above. -/
def step (h : Vec S Y) (a : A) : Vec S Y := fun i =>
  clip (drive (fun _ _ => 0) (fun _ _ => 0) (B M) (hot a) h i)

theorem aligned_step (a : A) (h : Vec S Y) (s : S)
    (aligned : ∀ r, h (.inl r) = hot s r) :
    step M h a = phi M (M.step s a) := by
  funext i
  rw [step, select_symbol, block_product M a h s aligned, phi_clip]

theorem one_step (s : S) (a : A) :
    step M (phi M s) a = phi M (M.step s a) :=
  aligned_step M a _ s (fun _ => rfl)

/-- No bound on the length of the trajectory is required. -/
theorem run_exact (s : S) (w : List A) :
    run (step M) (phi M s) w = phi M (run M.step s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => rw [run_cons, one_step, ih, run_cons]

def terminal (w : List A) : Vec S Y := run (step M) (phi M M.root) w

theorem output_coordinate (w : List A) (y : Y) :
    terminal M w (.inr y) = hot (M.eval w) y := by
  rw [terminal, run_exact]
  rfl

theorem correct_error (w : List A) :
    squareError (terminal M w) (M.eval w) = 0 := by
  simp [squareError, output_coordinate, hot]

theorem wrong_error (w : List A) (y : Y) (hy : y ≠ M.eval w) :
    squareError (terminal M w) y = 1 := by
  norm_num [squareError, output_coordinate, hot, hy]

theorem gaussian_strict (σ : ℝ) (hσ : 0 < σ) (w : List A) (y : Y) (hy : y ≠ M.eval w) :
    activation σ (terminal M w) y < activation σ (terminal M w) (M.eval w) := by
  rw [activation, activation, Real.exp_lt_exp, correct_error, wrong_error M w y hy,
      neg_zero, zero_div]
  exact div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) (pow_pos hσ 2))

/-- The true detector has zero normalized squared error and passes every
nonnegative threshold. All other detectors score strictly lower. -/
theorem realization (σ : ℝ) (hσ : 0 < σ) (ρ : Y → ℝ) (hρ : ∀ y, 0 ≤ ρ y) :
    Fintype.card (Node S Y) = Fintype.card S + Fintype.card Y ∧
    ∀ w : List A, terminal M w = phi M (run M.step M.root w) ∧
      squareError (terminal M w) (M.eval w) / σ^2 ≤ ρ (M.eval w) ∧
      activation σ (terminal M w) (M.eval w) = 1 ∧
      ∀ y, y ≠ M.eval w →
        activation σ (terminal M w) y < activation σ (terminal M w) (M.eval w) := by
  refine ⟨node_count _ _, fun w => ⟨run_exact M _ w, ?_, ?_, gaussian_strict M σ hσ w⟩⟩
  · rw [correct_error, zero_div]
    exact hρ _
  · simp [activation, correct_error]

/-- Identification on the legal domain transfers to the physical detector. -/
theorem transfer (F : List A → Y) (legal : Set (List A))
    (he : ∀ w ∈ legal, M.eval w = F w) (σ : ℝ) (hσ : 0 < σ) :
    ∀ w ∈ legal, squareError (terminal M w) (F w) = 0 ∧
      ∀ y, y ≠ F w → activation σ (terminal M w) y < activation σ (terminal M w) (F w) := by
  intro w hw
  rw [← he w hw]
  exact ⟨correct_error M w, gaussian_strict M σ hσ w⟩

end RC.KPlus
