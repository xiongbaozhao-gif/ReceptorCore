import RationalRC
import Mathlib.Computability.PostTuringMachine

/-! Two rational coordinates store the two semi-infinite, eventually blank
halves of a genuine mathlib TM0 tape. Zero digit is the blank. -/
set_option autoImplicit false
namespace RC.TapeCode
open Turing RC.Rational

abbrev Sym (m : ℕ) := Fin (m+1)
variable {m : ℕ}

def radix (m : ℕ) : ℚ := 4 * (m : ℚ) + 4
def digit (a : Sym m) : ℚ := 4 * (a.val : ℚ)
theorem radix_pos (m : ℕ) : 0 < radix m := by
  unfold radix
  linarith [Nat.cast_nonneg (α := ℚ) m]

def raw : List (Sym m) → ℚ
  | [] => 0
  | a :: t => (digit a + raw t) / radix m

theorem blank (n : ℕ) : raw (List.replicate n (default : Sym m)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : digit (default : Sym m) = 0 := by
      change (4:ℚ) * ((0:ℕ):ℚ) = 0
      simp
    rw [List.replicate_succ,raw,h,ih,add_zero,zero_div]

theorem extends_blank (a b : List (Sym m)) (h : BlankExtends a b) : raw a = raw b := by
  obtain ⟨n,rfl⟩ := h
  induction a with
  | nil => exact (blank (m := m) n).symm
  | cons i a ih => rw [List.cons_append,raw,raw,ih]

def code (l : ListBlank (Sym m)) := l.liftOn raw extends_blank

theorem box (l : ListBlank (Sym m)) : 0 ≤ code l ∧ code l ≤ 1 := by
  induction l using ListBlank.induction_on with
  | _ a =>
    change 0 ≤ raw a ∧ raw a ≤ 1
    induction a with
    | nil => simp [raw]
    | cons i a ih =>
      rw [raw]
      constructor
      · exact div_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) ih.1)
          (radix_pos m).le
      · rw [div_le_iff₀ (radix_pos m)]
        have hi : (i.val : ℚ) ≤ m := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
        unfold digit radix
        linarith [ih.2]

theorem cons (a : Sym m) (l : ListBlank (Sym m)) :
    code (l.cons a) = (digit a + code l) / radix m := by
  induction l using ListBlank.induction_on with
  | _ t => rfl

theorem split (l : ListBlank (Sym m)) :
    radix m * code l = digit l.head + code l.tail := by
  have eq := cons l.head l.tail
  rw [ListBlank.cons_head_tail] at eq
  exact (mul_comm _ _).trans ((eq_div_iff (radix_pos m).ne').mp eq)

theorem pop (l : ListBlank (Sym m)) :
    radix m * code l - digit l.head = code l.tail := by rw [split,add_sub_cancel_left]

theorem spaced (a b : Sym m) (h : a < b) : digit a + 4 ≤ digit b := by
  have n : (a.val:ℚ)+1 ≤ b.val := by exact_mod_cast (show a.val+1 ≤ b.val from h)
  unfold digit
  linarith

def test (a : Sym m) (x : ℚ) (hi : Bool) :=
  sat (radix m * x - digit a + (if hi then -1 else 1))

theorem read_digit (a : Sym m) (l : ListBlank (Sym m)) :
    test a (code l) false - test a (code l) true = if a = l.head then 1 else 0 := by
  simp only [test, split, Bool.false_eq_true, ↓reduceIte]
  have b := box l.tail
  rcases lt_trichotomy a l.head with h|h|h
  · have z := spaced a l.head h
    rw [if_neg h.ne,sat_top (by linarith),sat_top (by linarith),sub_self]
  · rw [if_pos h,h,sat_top (by linarith),sat_bot (by linarith),sub_zero]
  · have z := spaced l.head a h
    rw [if_neg h.ne',sat_bot (by linarith),sat_bot (by linarith),sub_self]

theorem head_eq {l r : ListBlank (Sym m)} (h : code l = code r) : l.head = r.head := by
  have ht := read_digit l.head l
  rw [h, read_digit,if_pos rfl] at ht
  exact Classical.byContradiction fun hn => zero_ne_one ((if_neg hn).symm.trans ht)

theorem injective : Function.Injective (code (m := m)) := by
  intro l r h
  apply ListBlank.ext
  intro n
  induction n generalizing l r with
  | zero => rw [ListBlank.nth_zero,ListBlank.nth_zero,head_eq h]
  | succ n ih =>
    rw [ListBlank.nth_succ,ListBlank.nth_succ]
    apply ih
    rw [← pop,← pop,h,head_eq h]

end RC.TapeCode
