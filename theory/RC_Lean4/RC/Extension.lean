import RC.Core
/-! Appendix A. One complete-word correction, with an exact finite enumeration.
    The old state space is copied intact. New coordinates record the matched
    prefix length; after any mismatch the computation stays in the old copy. -/
set_option autoImplicit false
namespace RC.Extension
variable {A Y S : Type}

abbrev State (S : Type) (x : List A) := Sum S (Fin (x.length + 1))

def states (L : List S) (x : List A) : List (State S x) :=
  L.map Sum.inl ++ (List.finRange (x.length + 1)).map Sum.inr

theorem states_length (L : List S) (x : List A) :
    (states L x).length = L.length + x.length + 1 := by
  simp [states, Nat.add_assoc]

theorem finRange_complete (n : Nat) (i : Fin n) : i ∈ List.finRange n := by
  have h : i.val < (List.finRange n).length := by simp
  have eq : (List.finRange n)[i.val] = i := by
    rw [List.getElem_finRange]; exact Fin.ext rfl
  exact eq ▸ List.getElem_mem h

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij eq
  have val := congrArg Fin.val eq
  rw [List.getElem_finRange, List.getElem_finRange] at val
  change i = j at val
  omega

theorem states_complete (L : List S) (all : ∀ s, s ∈ L) (x : List A) :
    ∀ q, q ∈ states L x := by
  intro q
  rw [states, List.mem_append]
  cases q with
  | inl s => exact Or.inl (List.mem_map.mpr ⟨s, all s, rfl⟩)
  | inr i => exact Or.inr (List.mem_map.mpr ⟨i, finRange_complete _ i, rfl⟩)

theorem states_nodup (L : List S) (nd : L.Nodup) (x : List A) :
    (states L x).Nodup := by
  unfold states List.Nodup
  rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
  refine ⟨?_, ?_, ?_⟩
  · exact List.Pairwise.imp_of_mem (fun _ _ h eq => h (Sum.inl.inj eq)) nd
  · exact List.Pairwise.imp_of_mem (fun _ _ h eq => h (Sum.inr.inj eq)) (finRange_nodup _)
  · intro a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    intro eq
    cases eq

variable [DecidableEq A]

def track (M : Machine A Y S) (x : List A) (i : Fin (x.length + 1)) : S :=
  run M.step M.root (x.take i.val)

def advance (M : Machine A Y S) (x : List A) : State S x → A → State S x
  | .inl s, a => .inl (M.step s a)
  | .inr i, a =>
    if h : i.val < x.length then
      if a = x[i.val] then .inr ⟨i.val + 1, by omega⟩
      else .inl (M.step (track M x i) a)
    else .inl (M.step (track M x i) a)

def extend (M : Machine A Y S) (x : List A) (y : Y) : Machine A Y (State S x) where
  root := .inr ⟨0, by omega⟩
  step := advance M x
  out := fun q => match q with
    | .inl s => M.out s
    | .inr i => if i.val < x.length then M.out (track M x i) else y

theorem run_old (M : Machine A Y S) (x : List A) (s : S) (w : List A) :
    run (advance M x) (.inl s) w = .inl (run M.step s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons a u ih => exact ih (M.step s a)

theorem old_response (M : Machine A Y S) (x : List A) (y : Y) (s : S) (w : List A) :
    (extend M x y).resp (.inl s) w = M.resp s w := by
  change (extend M x y).out (run (advance M x) (.inl s) w) = _
  rw [run_old]
  rfl

omit [DecidableEq A] in
theorem track_succ (M : Machine A Y S) (x : List A) (i : Fin (x.length + 1))
    (hi : i.val < x.length) :
    track M x ⟨i.val + 1, by omega⟩ = M.step (track M x i) x[i.val] := by
  change run M.step M.root (x.take (i.val + 1)) = _
  rw [List.take_succ_eq_append_getElem hi, run_append]
  rfl

/-- Formula (20). Compare an arbitrary continuation with the unmatched suffix. -/
theorem copy_response (M : Machine A Y S) (x : List A) (y : Y)
    (i : Fin (x.length + 1)) (w : List A) :
    (extend M x y).resp (.inr i) w =
    if w = x.drop i.val then y else M.resp (track M x i) w := by
  induction w generalizing i with
  | nil =>
    change (if i.val < x.length then M.out (track M x i) else y) =
      if [] = x.drop i.val then y else M.out (track M x i)
    by_cases hi : i.val < x.length
    · rw [if_pos hi, List.drop_eq_getElem_cons hi, if_neg (by nofun)]
    · rw [if_neg hi, List.drop_eq_nil_of_le (Nat.le_of_not_lt hi), if_pos rfl]
  | cons a tail ih =>
    change (extend M x y).resp (advance M x (.inr i) a) tail =
      if a :: tail = x.drop i.val then y else M.resp (M.step (track M x i) a) tail
    by_cases hi : i.val < x.length
    · rw [List.drop_eq_getElem_cons hi, advance, dif_pos hi]
      by_cases matchChar : a = x[i.val]
      · subst a
        rw [if_pos rfl, ih, track_succ M x i hi]
        simp only [List.cons.injEq, true_and, and_true]
      · rw [if_neg matchChar, old_response, if_neg (fun e => matchChar (List.cons.inj e).1)]
    · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hi), advance, dif_neg hi, old_response,
          if_neg (by simp)]

/-- Formula (19), including x = [] and nonempty strict extensions of x. -/
theorem single_edit (M : Machine A Y S) (x : List A) (y : Y) (w : List A) :
    (extend M x y).eval w = if w = x then y else M.eval w := by
  have h := copy_response M x y ⟨0, by omega⟩ w
  simpa only [track, List.drop_zero, List.take_zero, run_nil] using h

theorem appendix_A (M : Machine A Y S) (L : List S)
    (nd : L.Nodup) (all : ∀ s, s ∈ L) (x : List A) (y : Y) :
    (states L x).Nodup ∧ (∀ q, q ∈ states L x) ∧
    (states L x).length = L.length + x.length + 1 ∧
    ∀ w, (extend M x y).eval w = if w = x then y else M.eval w :=
  ⟨states_nodup L nd x, states_complete L all x, states_length L x, single_edit M x y⟩

theorem preserve_taught (M : Machine A Y S) (F : List A → Y) (taught : List A → Prop)
    (old : ∀ w, taught w → M.eval w = F w) (x w : List A) (h : taught w ∨ w = x) :
    (extend M x (F x)).eval w = F w := by
  rw [single_edit]
  by_cases eq : w = x
  · simp [eq]
  · rw [if_neg eq]
    exact old w (h.resolve_right eq)

end RC.Extension
