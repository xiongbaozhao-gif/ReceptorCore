import RC.Order
import RC.Generalization

/-! A computable inverse to the shortlex code, also for a unary alphabet. -/
set_option autoImplicit false
namespace RC.Alphabet
variable {A : Type} (C : Alphabet A)

/-- Omitting one digit would inject all m symbols into only m-1 slots. -/
theorem digit_surj (d : Nat) (hd : d < C.size) : ∃ a, C.digit a = d := by
  apply Classical.byContradiction
  intro hn
  let rest := (List.range C.size).erase d
  have hmem : ∀ a ∈ C.letters, C.digit a ∈ rest := by
    intro a _
    have ne : C.digit a ≠ d := fun h => hn ⟨a, h⟩
    exact (List.mem_erase_of_ne ne).mpr (List.mem_range.mpr (C.bound a))
  have hl := RC.length_of_embedding C.letters rest C.digit C.unique hmem
    (fun _ _ _ _ e => C.inj e)
  have he : rest.length = C.size - 1 := by
    unfold rest
    rw [List.length_erase_of_mem (List.mem_range.mpr hd), List.length_range]
  change C.size ≤ rest.length at hl
  omega

/-- Look up a digit by a finite scan of the alphabet. Decoding always supplies
an in-range digit, so the fallback is unreachable in decode. -/
def letterOfDigit (d : Nat) : A :=
  (C.letters.find? (fun a => C.digit a == d)).getD (C.letters[0]'C.pos)

theorem digit_letterOfDigit (d : Nat) (hd : d < C.size) :
    C.digit (C.letterOfDigit d) = d := by
  unfold letterOfDigit
  cases h : C.letters.find? (fun a => C.digit a == d) with
  | none =>
    obtain ⟨a, ha⟩ := C.digit_surj d hd
    exact False.elim ((List.find?_eq_none.mp h) a (C.complete a) (by simp [ha]))
  | some a =>
    have e := List.find?_some h
    change C.digit a = d
    simpa using e

/-- Code k+1 ends in digit k mod m, and its proper prefix has code k / m. -/
def decode : Nat → List A
  | 0 => []
  | k+1 => decode (k / C.size) ++ [C.letterOfDigit (k % C.size)]
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

@[simp] theorem code_decode (n : Nat) : C.code (C.decode n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [decode, code]
    | succ k =>
      rw [decode, app, ih (k / C.size) (Nat.lt_succ_of_le (Nat.div_le_self _ _))]
      have hd := C.digit_letterOfDigit (k % C.size) (Nat.mod_lt k C.pos)
      simp only [List.length_cons, List.length_nil, Nat.pow_one, code, Nat.pow_zero,
        Nat.mul_one, Nat.zero_add, Nat.add_zero, hd]
      have h := Nat.div_add_mod k C.size
      rw [Nat.mul_comm (k / C.size) C.size]
      omega

@[simp] theorem decode_code (w : List A) : C.decode (C.code w) = w :=
  C.code_inj (C.code_decode (C.code w))

end RC.Alphabet
