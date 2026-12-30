import RC.Stream

/-!
Finite data snapshots for the ordered online learner. A transition row has
one symbol/index pair per letter. Destination words are stored only once,
in names. The default total extension on words outside names is recovered
exactly, so unpacking is valid even for subsequent edits of the network.
-/
set_option autoImplicit false
namespace RC.Online
variable {A Y : Type} {C : Alphabet A} {N : Net A Y} {s : Wd A}

/-- No teacher, functions, previous snapshots or update log are fields. -/
structure Snapshot (A Y : Type) where
  names : List (Wd A)
  rootLabel : Y
  transitions : List (List (A × Nat))
  outputs : List Y
  deriving Repr

/-- This extra invariant determines both functions outside the finite table. -/
def Exterior (N : Net A Y) : Prop :=
  ∀ t, t ∉ N.names → (∀ b, N.step t b = []) ∧ N.out t = N.out []

theorem Valid.prefix_named (h : Valid C N) (x z : Wd A)
    (hm : x ++ z ∈ N.names) : x ∈ N.names := by
  have hx := h.reach_mem x
  rcases Nat.lt_or_eq_of_le (h.reach_le x) with lt | eq
  · have hh := h.access _ hm
    rw [reach_app] at hh
    have bad := Nat.lt_of_le_of_lt (down_run C N.step h.down (N.reach x) z) (C.right lt z)
    rw [hh] at bad
    exact False.elim (Nat.lt_irrefl _ bad)
  · rwa [C.code_inj eq] at hx

/-- Access words have fewer symbols than there are states. All their
prefixes are also names, including both endpoints. -/
theorem Valid.name_length_lt (h : Valid C N) (p : Wd A) (hp : p ∈ N.names) :
    p.length < N.names.length := by
  have hl := length_of_embedding (List.range (p.length+1)) N.names
    (fun i => p.take i) List.nodup_range (by
      intro i _
      exact h.prefix_named (p.take i) (p.drop i) (by rwa [List.take_append_drop])) (by
      intro i hi j hj he
      have hi' : i ≤ p.length := Nat.le_of_lt_succ (List.mem_range.mp hi)
      have hj' : j ≤ p.length := Nat.le_of_lt_succ (List.mem_range.mp hj)
      have he' := congrArg List.length he
      simpa only [List.length_take, Nat.min_eq_left hi', Nat.min_eq_left hj'] using he')
  rw [List.length_range] at hl
  exact hl

variable [DecidableEq A]

private theorem indexed {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (x : α) (hx : x ∈ xs) :
    xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => simp at hx
  | cons b xs ih =>
    by_cases e : b = x
    · subst b
      rw [List.idxOf_cons_self, List.getElem?_cons_zero]
    · have hm := (List.mem_cons.mp hx).resolve_left (Ne.symm e)
      simp [List.idxOf_cons, beq_eq_false_iff_ne.mpr e, ih hm]

private theorem stored {B : Type} (xs : List (Wd A)) (f : Wd A → B)
    (x : Wd A) (hx : x ∈ xs) : (xs.map f)[xs.idxOf x]? = some (f x) := by
  rw [List.getElem?_map, indexed xs x hx]
  rfl

private theorem missing {B : Type} (xs : List (Wd A)) (f : Wd A → B)
    (x : Wd A) (hx : x ∉ xs) : (xs.map f)[xs.idxOf x]? = none := by
  rw [List.idxOf_eq_length hx]
  exact List.getElem?_eq_none (by simp)

private theorem by_symbol (xs : List A) (f : A → Nat) (x : A) (hx : x ∈ xs) :
    (xs.map (fun a => (a, f a))).lookup x = some (f x) := by
  induction xs with
  | nil => simp at hx
  | cons b xs ih =>
    by_cases e : x = b
    · subst b
      simp [List.lookup_cons]
    · have hm := (List.mem_cons.mp hx).resolve_left e
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr e, ih hm]

def pack (C : Alphabet A) (N : Net A Y) : Snapshot A Y where
  names := N.names
  rootLabel := N.out []
  transitions := N.names.map fun t =>
    C.letters.map fun b => (b, N.names.idxOf (N.step t b))
  outputs := N.names.map N.out

def unpack (P : Snapshot A Y) : Net A Y where
  names := P.names
  step := fun t b =>
    match P.transitions[P.names.idxOf t]? with
    | none => []
    | some row =>
      match row.lookup b with
      | none => []
      | some i => P.names[i]?.getD []
  out := fun t => P.outputs[P.names.idxOf t]?.getD P.rootLabel

/-- The two operations are inverse on every valid, canonically extended net. -/
theorem unpack_pack (C : Alphabet A) (N : Net A Y) (hv : Valid C N)
    (he : Exterior N) : unpack (pack C N) = N := by
  have hs : (unpack (pack C N)).step = N.step := by
    funext t b
    simp only [unpack, pack]
    by_cases ht : t ∈ N.names
    · rw [stored _ _ _ ht]
      have hrow := by_symbol C.letters (fun a => N.names.idxOf (N.step t a)) b (C.complete b)
      simp only [hrow, indexed _ _ (hv.closed _ ht b), Option.getD_some]
    · rw [missing _ _ _ ht]
      exact ((he t ht).1 b).symm
  have ho : (unpack (pack C N)).out = N.out := by
    funext t
    simp only [unpack, pack]
    by_cases ht : t ∈ N.names
    · rw [stored _ _ _ ht]
      rfl
    · rw [missing _ _ _ ht]
      exact (he t ht).2.symm
  exact congr (congrArg (fun f g => (⟨N.names, f, g⟩ : Net A Y)) hs) ho

theorem Exterior.redirect (h : Exterior N) (hs : s ∈ N.names) (a : A) (r : Wd A) :
    Exterior (N.redirect s a r) := by
  intro t ht
  have hn : t ≠ s := fun e => ht (e.symm ▸ hs)
  obtain ⟨hf, ho⟩ := h t ht
  refine ⟨?_, ho⟩
  intro b
  have he : ¬ (t = s ∧ b = a) := fun hc => hn hc.1
  exact (if_neg he : (N.redirect s a r).step t b = N.step t b).trans (hf b)

theorem Exterior.copy (h : Exterior N) (hs : s ∈ N.names) (a : A) :
    Exterior (N.copy s a) := by
  intro t ht
  have ht' : t ∉ N.names := fun hm => ht (List.mem_cons_of_mem _ hm)
  have ha : t ≠ s ++ [a] := fun e => ht (List.mem_cons.mpr (.inl e))
  have hn : t ≠ s := fun e => ht' (e.symm ▸ hs)
  have hr : ([] : Wd A) ≠ s ++ [a] := by simp
  obtain ⟨hf, ho⟩ := h t ht'
  constructor
  · intro b
    have he : ¬ (t = s ∧ b = a) := fun hc => hn hc.1
    simp only [Net.copy, if_neg ha, if_neg he, hf]
  · simp only [Net.copy, if_neg ha, if_neg hr, ho]

theorem Exterior.relabel (h : Exterior N) (hs : s ∈ N.names) (hne : [] ≠ s) (y : Y) :
    Exterior (N.relabel s y) := by
  intro t ht
  have hn : t ≠ s := fun e => ht (e.symm ▸ hs)
  obtain ⟨hf, ho⟩ := h t ht
  refine ⟨hf, ?_⟩
  simp only [Net.relabel, if_neg hn, if_neg hne, ho]

variable [DecidableEq Y]

theorem Exterior.repair_ok (h : Exterior N) (hs : s ∈ N.names)
    (C : Alphabet A) (y : Y) (a : A) (v : Wd A) :
    Exterior (repair C y N s a v) := by
  induction v generalizing N s a with
  | nil =>
    rw [repair]
    split
    · exact h.redirect hs a _
    · exact (h.copy hs a).relabel List.mem_cons_self (by simp) y
  | cons b t ih =>
    rw [repair]
    split
    · exact h.redirect hs a _
    · exact ih (h.copy hs a) List.mem_cons_self b

theorem exterior_train (C : Alphabet A) (F : Wd A → Y) (n : Nat) :
    Exterior (train C F n) := by
  induction n with
  | zero => exact fun _ _ => ⟨fun _ => rfl, rfl⟩
  | succ j ih =>
    rw [train]
    by_cases good : (train C F j).answer (C.decode (j+1)) = F (C.decode (j+1))
    · rw [update, if_pos good]
      exact ih
    · obtain ⟨e, hcut, hchg⟩ := update_error (theorem_three C F j) (C.code_decode (j+1)) good
      rw [update, if_neg good, hcut]
      exact ih.repair_ok hchg.source C _ e.a e.v

theorem unpack_pack_train (C : Alphabet A) (F : Wd A → Y) (n : Nat) :
    unpack (pack C (train C F n)) = train C F n :=
  unpack_pack C _ (theorem_three C F n).valid (exterior_train C F n)

/-- Initialize from the answer to the empty word alone. -/
def snapshotStart (C : Alphabet A) (emptyAnswer : Y) : Snapshot A Y :=
  pack C (initial A emptyAnswer)

/-- The executable single-event API. The next word and its label are supplied
by the caller. This function has no teacher argument or history argument. -/
def snapshotStep (C : Alphabet A) (P : Snapshot A Y) (w : Wd A) (y : Y) :
    Snapshot A Y :=
  pack C (update C (unpack P) w y)

theorem snapshot_step_train (C : Alphabet A) (F : Wd A → Y) (n : Nat) :
    snapshotStep C (pack C (train C F n)) (C.decode (n+1)) (F (C.decode (n+1))) =
      pack C (train C F (n+1)) := by
  rw [snapshotStep, unpack_pack_train]
  rfl

/-- A driver used to relate repeated finite-data updates to the specification. -/
def snapshotTrain (C : Alphabet A) (F : Wd A → Y) : Nat → Snapshot A Y
  | 0 => snapshotStart C (F [])
  | n+1 => let w := C.decode (n+1)
           snapshotStep C (snapshotTrain C F n) w (F w)

theorem snapshot_train_eq (C : Alphabet A) (F : Wd A → Y) (n : Nat) :
    snapshotTrain C F n = pack C (train C F n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [snapshotTrain, ih]
    exact snapshot_step_train C F n

theorem snapshot_exact (C : Alphabet A) (F : Wd A → Y) (n : Nat) :
    unpack (snapshotTrain C F n) = train C F n := by
  rw [snapshot_train_eq, unpack_pack_train]

/-- The single-event API implements the next ordered step for every target. -/
theorem snapshot_next (C : Alphabet A) (F : Wd A → Y) (n : Nat)
    (w : Wd A) (hw : C.code w = n+1) :
    snapshotStep C (snapshotTrain C F n) w (F w) = snapshotTrain C F (n+1) := by
  rw [snapshotTrain, ← hw, C.decode_code]

/-- Shape bounds count symbols, labels and index slots, not arbitrary raw
representations of the alphabet or the output type. -/
structure TableShape (C : Alphabet A) (P : Snapshot A Y) : Prop where
  nd : P.names.Nodup
  root : [] ∈ P.names
  nameBound : ∀ p ∈ P.names, p.length < P.names.length
  outputCount : P.outputs.length = P.names.length
  rowCount : P.transitions.length = P.names.length
  rows : ∀ row ∈ P.transitions, row.length = C.size ∧ row.map Prod.fst = C.letters ∧
    ∀ e ∈ row, e.2 < P.names.length

omit [DecidableEq A] [DecidableEq Y] in
theorem TableShape.edgeCount {P : Snapshot A Y} (h : TableShape C P) :
    P.transitions.flatten.length = P.names.length * C.size := by
  have width (rows : List (List (A × Nat))) (hw : ∀ row ∈ rows, row.length = C.size) :
      rows.flatten.length = rows.length * C.size := by
    induction rows with
    | nil => simp
    | cons r rs ih =>
      have hi := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
      rw [List.flatten_cons, List.length_append, hw r List.mem_cons_self, hi,
          List.length_cons, Nat.succ_mul, Nat.add_comm]
  rw [width P.transitions (fun r hr => (h.rows r hr).1), h.rowCount]

omit [DecidableEq Y] in
theorem pack_shape (C : Alphabet A) (N : Net A Y) (hv : Valid C N) :
    TableShape C (pack C N) := by
  refine ⟨hv.nd, hv.root, hv.name_length_lt, List.length_map _, List.length_map _, ?_⟩
  intro row hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  refine ⟨List.length_map _, ?_, ?_⟩
  · simp [List.map_map, Function.comp_def]
  · intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    exact List.idxOf_lt_length (hv.closed s hs a)

theorem snapshot_shape (C : Alphabet A) (F : Wd A → Y) (n : Nat) :
    TableShape C (snapshotTrain C F n) := by
  rw [snapshot_train_eq]
  exact pack_shape C _ (theorem_three C F n).valid

theorem snapshot_size_bound (C : Alphabet A) (F : Wd A → Y)
    (classes : List (Behavior F)) (hc : ∀ c, c ∈ classes) (n : Nat) :
    (snapshotTrain C F n).names.length ≤ classes.length ∧
    (snapshotTrain C F n).outputs.length ≤ classes.length ∧
    (snapshotTrain C F n).transitions.flatten.length ≤ classes.length * C.size := by
  have h := snapshot_shape C F n
  have hk : (snapshotTrain C F n).names.length ≤ classes.length := by
    rw [snapshot_train_eq]
    exact (theorem_three C F n).le_classes classes hc
  rw [h.outputCount, h.edgeCount]
  exact ⟨hk, hk, Nat.mul_le_mul_right _ hk⟩

end RC.Online
