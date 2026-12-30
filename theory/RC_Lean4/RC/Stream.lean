import RC.Repair
import RC.Decode
import RC.Restriction
import RC.Counting

/-! Executable ordered training and its invariants. The words have codes
0,1,...,n. The observation at code n is the only label used in that update. -/
set_option autoImplicit false
namespace RC.Online
variable {A Y S : Type} {C : Alphabet A} {F : Wd A → Y}
  {N R : Net A Y} {n : Nat} {w s v : Wd A} {a : A}

abbrev Ticket (A : Type) := Wd A × A × Wd A

def Blocked (C : Alphabet A) (F : Wd A → Y) (n : Nat) (t : Ticket A) : Prop :=
  ∃ z, C.code ((t.1 ++ [t.2.1]) ++ z) ≤ n ∧ C.code (t.2.2 ++ z) ≤ n ∧
    F ((t.1 ++ [t.2.1]) ++ z) ≠ F (t.2.2 ++ z)

theorem Blocked.next {t : Ticket A} (h : Blocked C F n t) : Blocked C F (n+1) t := by
  obtain ⟨z,hp,hq,hd⟩ := h
  exact ⟨z,Nat.le_succ_of_le hp,Nat.le_succ_of_le hq,hd⟩

theorem Correct.excludes (h : Correct C F n N) {t : Ticket A}
    (hs : t.1 ∈ N.names) (hq : t.2.2 ∈ N.names) (hb : Blocked C F n t) :
    N.step t.1 t.2.1 ≠ t.2.2 := by
  intro e
  obtain ⟨z,hp,hq',hd⟩ := hb
  apply hd
  rw [← h.fit _ hp, ← h.fit _ hq', at_edge (h.valid.access _ hs),e,
      answer_app,h.valid.access _ hq]

theorem Correct.separated (h : Correct C F n N) :
    ∀ p ∈ N.names, ∀ q ∈ N.names, p ≠ q →
      ∃ z, C.code (p ++ z) ≤ n ∧ C.code (q ++ z) ≤ n ∧ F (p ++ z) ≠ F (q ++ z) := by
  intro p hp q hq hne
  rcases Nat.lt_or_gt_of_ne (show C.code p ≠ C.code q from
    fun e => hne (C.code_inj e)) with hl | hg
  · obtain ⟨z,hq',hp',hd⟩ := h.sep _ hq _ hl
    exact ⟨z,hp',hq',hd.symm⟩
  · exact h.sep _ hp _ hg

theorem Correct.minimal (h : Correct C F n N) (M : Machine A Y S) (states : List S)
    (all : ∀ i, i ∈ states) (agree : ∀ u, C.code u ≤ n → M.eval u = F u) :
    N.names.length ≤ states.length :=
  separated_minimal F (fun u => C.code u ≤ n) M N.names states
    h.valid.nd h.separated agree all

theorem Correct.le_classes (h : Correct C F n N)
    (classes : List (Behavior F)) (hc : ∀ c, c ∈ classes) :
    N.names.length ≤ classes.length :=
  h.minimal (quotientMachine F) classes hc (by intro u _; rw [quotient_exact])

theorem Pending.reject (h : Pending C F w N) (hs : s ∈ N.names)
    (he : C.code (N.step s a) < C.code (s++[a])) (hw : w = (s++[a])++v) :
    Blocked C F (C.code w) (s,a,N.step s a) := by
  have hq := h.valid.closed _ hs a
  have hl := C.right he v
  rw [←hw] at hl
  refine ⟨v,by simp only [←hw]; exact Nat.le_refl _,Nat.le_of_lt hl,?_⟩
  change F ((s++[a])++v) ≠ F (N.step s a ++ v)
  rw [←hw,←h.old _ hl,answer_app,h.valid.access _ hq]
  have heq := at_edge (h.valid.access _ hs) a v
  rw [←hw] at heq
  exact fun e => h.wrong (heq.trans e.symm)

/-- This names the first merge. The rest of the round may itself clone repeatedly. -/
structure Change (C : Alphabet A) (F : Wd A → Y) (N R : Net A Y)
    (w : Wd A) (e : Cut A) : Prop where
  source : e.s ∈ N.names
  factor : w = (e.s ++ [e.a]) ++ e.v
  blocked : Blocked C F (C.code w) (e.s,e.a,N.step e.s e.a)
  result : Repaired C F N w e.s e.a e.v R

variable [DecidableEq A] [DecidableEq Y]

theorem update_error (h : Correct C F n N) (hw : C.code w = n+1)
    (wrong : N.answer w ≠ F w) :
    ∃ e, seek N [] w = some e ∧ Change C F N (update C N w (F w)) w e := by
  have new : [] ++ w ∉ N.names := by
    intro hm
    have hl := h.seen _ hm
    change C.code w ≤ n at hl
    omega
  obtain ⟨e,eq,hs,ef,he⟩ := find_cut h.valid [] h.valid.root w new
  change w = _ at ef
  have hp : Pending C F w N :=
    ⟨h.toBase.next (by omega), fun x hx => h.fit _ (by omega),wrong⟩
  refine ⟨e,eq,hs,ef,hp.reject hs he ef,?_⟩
  rw [update,if_neg wrong,eq]
  exact repair_correct hp hs he ef

theorem update_ok (h : Correct C F n N) (hw : C.code w = n+1) :
    let R := update C N w (F w)
    Correct C F (n+1) R ∧ (∀ i ∈ N.names, i ∈ R.names) ∧
       R.names.length ≤ N.names.length + w.length := by
  by_cases he : N.answer w = F w
  · simp only [update,if_pos he]
    refine ⟨⟨h.toBase.next (Nat.le_succ _),?_⟩,fun i hi => hi,Nat.le_add_right _ _⟩
    intro x hx
    by_cases eq : C.code x = C.code w
    · rw [C.code_inj eq,he]
    · exact h.fit _ (by omega)
  · obtain ⟨e,_,hr⟩ := update_error h hw he
    have ok := hr.result.correct
    rw [hw] at ok
    refine ⟨ok,hr.result.inc,?_⟩
    have hl := hr.result.size
    have el := congrArg List.length hr.factor
    simp only [List.length_append,List.length_cons,List.length_nil] at el
    omega

/-- train C F n is a fold on exactly the n+1 labels of codes 0 through n. -/
def train (C : Alphabet A) (F : Wd A → Y) : Nat → Net A Y
  | 0 => initial A (F [])
  | j+1 => let w := C.decode (j+1)
           update C (train C F j) w (F w)

theorem theorem_three (C : Alphabet A) (F : Wd A → Y) (n : Nat) :
    Correct C F n (train C F n) := by
  induction n with
  | zero => exact initial_ok C F
  | succ j ih => exact (update_ok ih (C.code_decode (j+1))).1

theorem train_inclusion (C : Alphabet A) (F : Wd A → Y) (n : Nat) :
    ∀ i ∈ (train C F n).names, i ∈ (train C F (n+1)).names :=
  (update_ok (theorem_three C F n) (C.code_decode (n+1))).2.1

theorem only_observed (C : Alphabet A) (F G : Wd A → Y) (n : Nat)
    (agree : ∀ x, C.code x ≤ n → F x = G x) :
    train C F n = train C G n := by
  induction n with
  | zero => simp [train,agree [] (Nat.zero_le _)]
  | succ j ih =>
    have eq := agree (C.decode (j+1)) (by simp)
    simp only [train,ih (fun x hx => agree x (Nat.le_succ_of_le hx)),eq]

end RC.Online
