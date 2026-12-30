import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §5.1, §5.3. Indices distinguish question, test order and paired trial.
These statements audit definitions and implications, not the observed data. -/
set_option autoImplicit false
noncomputable section
namespace RC.Metrics
variable {I J : Type} [DecidableEq I]

def accuracy (P : Finset I) (n : ℕ) := (P.card : ℝ) / n
def forgot (P Q : Finset I) := ((P \ Q).card : ℝ) / P.card
def recovered (P Q : Finset I) := ((Q \ P).card : ℝ) / P.card
def relativeDrop (P Q : Finset I) (n : ℕ) :=
  1 - accuracy Q n / accuracy P n

theorem balance (P Q : Finset I) :
    (P \ Q).card + Q.card = (Q \ P).card + P.card := by
  rw [Finset.card_sdiff_add_card, Finset.card_sdiff_add_card,Finset.union_comm]

theorem paired_bounds (P Q : Finset I) (hp : P.Nonempty) :
    0 ≤ forgot P Q ∧ forgot P Q ≤ 1 := by
  have p : 0 < (P.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hp)
  refine ⟨div_nonneg (Nat.cast_nonneg _) p.le,(div_le_one p).mpr ?_⟩
  exact Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)

theorem no_loss (P Q : Finset I) (hp : P.Nonempty) :
    forgot P Q = 0 ↔ P ⊆ Q := by
  have p : (P.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hp)).ne'
  simp [forgot,div_eq_zero_iff,p,Finset.sdiff_eq_empty_iff_subset]

theorem exact_difference (P Q : Finset I) {n : ℕ} (h : 0 < n) (hp : P.Nonempty) :
    relativeDrop P Q n = forgot P Q - recovered P Q := by
  have e : ((P \ Q).card : ℝ) + Q.card = ((Q \ P).card : ℝ) + P.card := by
    exact_mod_cast balance P Q
  have p : (P.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hp)).ne'
  have hn : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr h).ne'
  unfold relativeDrop accuracy forgot recovered
  rw [div_div_div_cancel_right₀ hn, ← sub_div, ← div_self p, ← sub_div]
  congr 1
  linarith

theorem same_metric_iff (P Q : Finset I) {n : ℕ} (h : 0 < n) (hp : P.Nonempty) :
    relativeDrop P Q n = forgot P Q ↔ Q ⊆ P := by
  have p : (P.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hp)).ne'
  rw [exact_difference P Q h hp]
  simp [recovered,div_eq_zero_iff,p,Finset.sdiff_eq_empty_iff_subset]

theorem unchanged_iff (P Q : Finset I) {n : ℕ} (h : 0 < n) (hp : P.Nonempty) :
    relativeDrop P Q n = 0 ↔ (P \ Q).card = (Q \ P).card := by
  have p : (P.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hp)).ne'
  rw [exact_difference P Q h hp,sub_eq_zero,forgot,recovered,div_left_inj' p]
  exact Nat.cast_inj

theorem equal_counts_can_forget (P Q : Finset I) {n : ℕ} (h : 0 < n)
    (hp : P.Nonempty) (same : P.card = Q.card) (diff : P ≠ Q) :
    relativeDrop P Q n = 0 ∧ 0 < forgot P Q := by
  refine ⟨(unchanged_iff P Q h hp).mpr (Finset.card_sdiff_comm same),?_⟩
  exact lt_of_le_of_ne (paired_bounds P Q hp).1 (fun e =>
    diff (Finset.eq_of_subset_of_card_le ((no_loss P Q hp).mp e.symm) same.ge))

def pairedMean (R : Finset J) (P Q : J → Finset I) :=
  (∑ r ∈ R, forgot (P r) (Q r)) / R.card

theorem mean_zero_iff (R : Finset J) (P Q : J → Finset I) (hr : R.Nonempty)
    (hp : ∀ j ∈ R, (P j).Nonempty) :
    pairedMean R P Q = 0 ↔ ∀ j ∈ R, P j ⊆ Q j := by
  have pos : (R.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hr)).ne'
  unfold pairedMean
  rw [div_eq_zero_iff,or_iff_left pos,Finset.sum_eq_zero_iff_of_nonneg
    (fun j hj => (paired_bounds _ _ (hp j hj)).1)]
  exact forall_congr' fun j => forall_congr' fun hj => no_loss _ _ (hp j hj)

omit [DecidableEq I] in
theorem perfect_iff (D P : Finset I) (hd : D.Nonempty) (h : P ⊆ D) :
    accuracy P D.card = 1 ↔ P = D := by
  have hd' : (D.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hd)).ne'
  rw [accuracy,div_eq_iff hd',one_mul,Nat.cast_inj]
  exact ⟨fun e => Finset.eq_of_subset_of_card_le h e.ge,fun e => congrArg Finset.card e⟩

omit [DecidableEq I] in
theorem max_error_iff (D : Finset I) (hd : D.Nonempty) (x y : I → ℝ) :
    D.sup' hd (fun i => |x i-y i|) = 0 ↔ ∀ i ∈ D, x i = y i := by
  constructor
  · intro h i hi
    have le := Finset.le_sup' (fun j => |x j-y j|) hi
    rw [h] at le
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm le (abs_nonneg _)))
  · intro h
    obtain ⟨i,hi⟩ := id hd
    have lo := Finset.le_sup' (fun j => |x j-y j|) hi
    exact le_antisymm (Finset.sup'_le hd _ (fun j hj => by simp [h j hj])) ((abs_nonneg _).trans lo)

theorem speed_iff (reference current : ℝ) (hc : 0 < current) :
    1 < reference / current ↔ current < reference := by
  rw [lt_div_iff₀ hc,one_mul]
end RC.Metrics
