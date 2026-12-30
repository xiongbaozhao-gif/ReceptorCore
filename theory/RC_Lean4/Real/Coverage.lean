import RC.Deployment
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Absolute number of distinct feedback events, as opposed to error-triggered
updates, and the finite endpoint of the infinite sequence of corrections. -/
set_option autoImplicit false
namespace RC.Coverage
open RC.Online
variable {A Y : Type} (C : Alphabet A)

theorem geometric_count (l : ℕ) :
    C.beginAt l = ∑ d ∈ Finset.range l, C.size ^ d := by
  induction l with
  | zero => simp [Alphabet.beginAt]
  | succ n ih =>
    rw [Alphabet.beginAt,ih,Finset.sum_range_succ,Nat.add_comm]

theorem exact_window (w : List A) (L : ℕ) :
    C.code w < C.beginAt (L+1) ↔ w.length ≤ L := by
  constructor
  · intro lt
    by_contra h
    exact (not_le_of_gt lt) ((C.begin_mono (Nat.lt_of_not_le h)).trans (C.bounds w).1)
  · intro h
    exact lt_of_lt_of_le (C.bounds w).2 (C.begin_mono (Nat.succ_le_succ h))

def positions (L : ℕ) : Fin (C.beginAt (L+1)) ≃ {w : List A // w.length ≤ L} where
  toFun i := ⟨C.decode i.val,(exact_window C _ _).mp (by rw [C.code_decode];exact i.isLt)⟩
  invFun w := ⟨C.code w.val,(exact_window C _ _).mpr w.property⟩
  left_inv i := Fin.ext (C.code_decode i.val)
  right_inv w := Subtype.ext (C.decode_code w.val)

/-- Includes the empty word. The cutoff is the last zero-based index. -/
theorem exact_sample_count (k : ℕ) :
    cutoff C k + 1 = ∑ d ∈ Finset.range (2*k-2+1), C.size ^ d := by
  rw [← geometric_count, cutoff]
  have h := (C.bounds ([] : List A)).2
  have p := C.begin_mono (Nat.succ_le_succ (Nat.zero_le (2*k-2)))
  change C.code [] < C.beginAt 1 at h
  exact Nat.sub_add_cancel (le_trans (Nat.le_trans (show 1 ≤ C.code [] + 1 by omega) h) p)

variable [DecidableEq A] [DecidableEq Y] (F : Wd A → Y)

/-- k is only a proof index, never an argument of the training algorithm. -/
theorem total_corrections (classes : List (Behavior F)) (all : ∀ x, x ∈ classes) :
    let K := classes.length
    let N := cutoff C K
    mistakes C F N ≤ C.size*K*(K-1) ∧ births C F N ≤ K-1 ∧
      ∀ j, N ≤ j → train C F j = train C F N ∧
        mistakes C F j = mistakes C F N ∧ births C F j = births C F N ∧
        (deployed C F j).eval = F := by
  intro K N
  obtain ⟨nb,ne⟩ := growth_and_errors C F classes all N
  refine ⟨ne,nb,?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    exact ⟨rfl,rfl,rfl,(deployed_eval _ _ _).trans (all_lengths C F classes all N le_rfl)⟩
  | succ j h ih =>
    obtain ⟨a,b,c⟩ := permanent C F classes all j h
    exact ⟨a.trans ih.1,b.trans ih.2.1,c.trans ih.2.2.1,
      (deployed_eval _ _ _).trans (all_lengths C F classes all _ (Nat.le_succ_of_le h))⟩

theorem per_stage_nodes (n : ℕ) :
    (RC.Physical.nodes (namesAt C F n).attach).length = (namesAt C F n).length + 1 := by
  rw [RC.Physical.nodes_length,List.length_attach]

theorem physical_growth (n : ℕ) :
    (∑ j ∈ Finset.range n, ((RC.Physical.nodes (namesAt C F (j+1)).attach).length -
       (RC.Physical.nodes (namesAt C F j).attach).length)) = births C F n := by
  induction n with
  | zero => simp [births]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,per_stage_nodes,per_stage_nodes,Nat.add_sub_add_right,births]

end RC.Coverage
