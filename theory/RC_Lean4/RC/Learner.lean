import RC.Network
import RC.Search

/-! The update reads only the current finite transition table, word and label.
No call to the unknown teacher occurs inside seek, choose, repair or update. -/
set_option autoImplicit false
namespace RC.Online
variable {A Y : Type}

structure Cut (A : Type) where
  s : Wd A
  a : A
  v : Wd A
  deriving Repr

variable [DecidableEq A]

def seek (N : Net A Y) (s : Wd A) : Wd A → Option (Cut A)
  | [] => none
  | a :: v => if N.step s a = s ++ [a] then seek N (s ++ [a]) v else some ⟨s,a,v⟩

variable [DecidableEq Y]
def choose (C : Alphabet A) (N : Net A Y) (s : Wd A) (a : A)
    (v : Wd A) (y : Y) : Option (Wd A) :=
  let pre := earlierPairs C N.machine N.names v
  let sorted := N.names.mergeSort (fun p q => decide (C.code p ≤ C.code q))
  sorted.find? fun r =>
    decide (C.code r < C.code (s ++ [a])) && decide (N.machine.resp r v = y) &&
    pre.contains (r,N.step s a)

def repair (C : Alphabet A) (y : Y) (N : Net A Y) (s : Wd A) (a : A) (v : Wd A) :
    Net A Y :=
  match choose C N s a v y with
  | some r => N.redirect s a r
  | none =>
    match v with
    | [] => (N.copy s a).relabel (s ++ [a]) y
    | b :: t => repair C y (N.copy s a) (s ++ [a]) b t
termination_by v.length

def update (C : Alphabet A) (N : Net A Y) (w : Wd A) (y : Y) : Net A Y :=
  if N.answer w = y then N else
  match seek N [] w with
  | some e => repair C y N e.s e.a e.v
  | none => N

def initial (A : Type) (y : Y) : Net A Y := ⟨[[]],fun _ _ => [],fun _ => y⟩

variable {C : Alphabet A} {N : Net A Y} {s v r : Wd A} {a : A} {y : Y}

def Candidate (C : Alphabet A) (N : Net A Y) (s : Wd A) (a : A) (v : Wd A)
    (y : Y) (r : Wd A) : Prop :=
  r ∈ N.names ∧ C.code r < C.code (s ++ [a]) ∧ N.machine.resp r v = y ∧
    ∀ z, C.code z < C.code v → N.machine.resp r z = N.machine.resp (N.step s a) z

theorem choose_some (h : Valid C N) (hs : s ∈ N.names)
    (e : choose C N s a v y = some r) : Candidate C N s a v y r := by
  unfold choose at e
  have mem : r ∈ N.names := List.mem_mergeSort.mp (List.mem_of_find?_eq_some e)
  have hc := List.find?_some e
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hc
  exact ⟨mem, hc.1.1,hc.1.2,
    (earlierPairs_spec C N.machine N.names r (N.step s a) v mem
      (h.closed _ hs _) h.closed).mp hc.2⟩

theorem choose_none (h : Valid C N) (hs : s ∈ N.names)
    (e : choose C N s a v y = none) : ∀ r, ¬ Candidate C N s a v y r := by
  intro t cand
  unfold choose at e
  apply List.find?_eq_none.mp e _ (List.mem_mergeSort.mpr cand.1)
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem]
  exact ⟨⟨cand.2.1,cand.2.2.1⟩,
    (earlierPairs_spec C N.machine N.names t (N.step s a) v cand.1
      (h.closed _ hs _) h.closed).mpr cand.2.2.2⟩

omit [DecidableEq Y] in
theorem find_cut (h : Valid C N) (s : Wd A) (hs : s ∈ N.names)
    (x : Wd A) (hnew : s ++ x ∉ N.names) :
    ∃ e, seek N s x = some e ∧ e.s ∈ N.names ∧
      s ++ x = (e.s ++ [e.a]) ++ e.v ∧
      C.code (N.step e.s e.a) < C.code (e.s ++ [e.a]) := by
  induction x generalizing s with
  | nil => simp [hs] at hnew
  | cons b x ih =>
    rw [seek]
    split
    · rename_i he
      obtain ⟨e,ef,em,ew,el⟩ := ih (s++[b]) (he ▸ h.closed s hs b) (by simpa using hnew)
      exact ⟨e,ef,em,by simpa using ew,el⟩
    · rename_i hne
      exact ⟨⟨s,b,x⟩,rfl,hs,by simp,Nat.lt_of_le_of_ne (h.down _ _) (fun e => hne (C.code_inj e))⟩

end RC.Online
