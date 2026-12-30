import RC.Order

/-! Dynamic programming for the suffix tests. The executable code never
    generates test words. Only one recursive call is made for each suffix. -/
set_option autoImplicit false
namespace RC
variable {A Y S : Type}

namespace PairSearch

/-- All pairs of listed states. Repetition in the input list is harmless. -/
def pairs (states : List S) : List (S × S) :=
  states.flatMap (fun i => states.map (fun j => (i,j)))

theorem mem_pairs (states : List S) (p q : S) :
    (p,q) ∈ pairs states ↔ p ∈ states ∧ q ∈ states := by
  simp [pairs]

/-- A table at suffix v stores agreement on lengths below |v|, on the
    entire layer |v|, and on the strictly earlier part of that layer. -/
structure Table (S : Type) where
  shorter : List (S × S)
  layer : List (S × S)
  before : List (S × S)

def Valid (C : Alphabet A) (M : Machine A Y S) (states : List S)
    (t : Table S) (v : List A) : Prop :=
  ∀ p ∈ states, ∀ q ∈ states,
    ((p,q) ∈ t.shorter ↔ ∀ x : List A, x.length < v.length →
      M.resp p x = M.resp q x) ∧
    ((p,q) ∈ t.layer ↔ ∀ x : List A, x.length = v.length →
      M.resp p x = M.resp q x) ∧
    ((p,q) ∈ t.before ↔ ∀ x : List A, x.length = v.length →
      C.code x < C.code v → M.resp p x = M.resp q x)

variable [DecidableEq S]

/-- Compare the first letter b with the current bound a. -/
def test (C : Alphabet A) (M : Machine A Y S) (t : Table S)
    (a : A) (u : S × S) (b : A) : Bool :=
  let pair := (M.step u.1 b, M.step u.2 b)
  if C.digit b < C.digit a then t.layer.contains pair
  else if C.digit b = C.digit a then t.before.contains pair
  else true

def advance (C : Alphabet A) (M : Machine A Y S) (allPairs : List (S × S))
    (t : Table S) (a : A) : Table S where
  shorter := t.shorter.filter (fun u => t.layer.contains u)
  layer := allPairs.filter (fun u =>
    C.letters.all (fun b => t.layer.contains (M.step u.1 b, M.step u.2 b)))
  before := allPairs.filter (fun u => C.letters.all (test C M t a u))

theorem test_spec (C : Alphabet A) (M : Machine A Y S) (states : List S)
    (t : Table S) (v : List A) (ht : Valid C M states t v)
    (hcl : ∀ i ∈ states, ∀ a, M.step i a ∈ states)
    (a b : A) (p q : S) (hp : p ∈ states) (hq : q ∈ states) :
    test C M t a (p,q) b = true ↔
    ∀ x : List A, x.length = v.length → C.code (b :: x) < C.code (a :: v) →
      M.resp (M.step p b) x = M.resp (M.step q b) x := by
  have h := (ht _ (hcl p hp b) _ (hcl q hq b)).2
  by_cases hl : C.digit b < C.digit a
  · simp only [test, if_pos hl, List.contains_iff_mem, h.1]
    exact ⟨fun f x hx _ => f x hx, fun f x hx => f x hx (C.cons_lt hx hl)⟩
  · by_cases he : C.digit b = C.digit a
    · have eq := C.inj he
      subst b
      simp only [test, if_neg hl, if_true, List.contains_iff_mem, h.2]
      constructor
      · intro f x hx hlt
        rw [Alphabet.code, Alphabet.code, hx] at hlt
        exact f x hx (Nat.add_lt_add_iff_left.mp hlt)
      · intro f x hx hlt
        exact f x hx (C.left hlt [a])
    · simp only [test, if_neg hl, if_neg he]
      constructor
      · intro _ x hx hlt
        have hg : C.digit a < C.digit b := by omega
        exact False.elim (Nat.lt_asymm hlt (C.cons_lt hx.symm hg))
      · intro _; trivial

theorem advance_valid (C : Alphabet A) (M : Machine A Y S) (states : List S)
    (t : Table S) (v : List A) (ht : Valid C M states t v)
    (hcl : ∀ i ∈ states, ∀ a, M.step i a ∈ states) (a : A) :
    Valid C M states (advance C M (pairs states) t a) (a :: v) := by
  intro p hp q hq
  have h := ht p hp q hq
  refine ⟨?_, ?_, ?_⟩
  · simp only [advance, List.mem_filter, List.contains_iff_mem,
      h.1, h.2.1, List.length_cons]
    constructor
    · rintro ⟨hshort,heq⟩ x hx
      by_cases he : x.length = v.length
      · exact heq x he
      · exact hshort x (by omega)
    · intro f
      exact ⟨fun x hx => f x (by omega), fun x hx => f x (by omega)⟩
  · simp only [advance, List.mem_filter, mem_pairs, hp, hq, true_and,
      List.all_eq_true, List.contains_iff_mem]
    constructor
    · intro f x hx
      cases x with
      | nil => simp at hx
      | cons b x =>
        have hl := (ht _ (hcl p hp b) _ (hcl q hq b)).2.1
        exact hl.mp (f b (C.complete b)) x (by simpa using hx)
    · intro f b _
      apply (ht _ (hcl p hp b) _ (hcl q hq b)).2.1.mpr
      intro x hx
      exact f (b :: x) (by simp [hx])
  · simp only [advance, List.mem_filter, mem_pairs, hp, hq, true_and,
      List.all_eq_true]
    constructor
    · intro f x hx hlt
      cases x with
      | nil => simp at hx
      | cons b x =>
        exact (test_spec C M states t v ht hcl a b p q hp hq).mp
          (f b (C.complete b)) x (by simpa using hx) hlt
    · intro f b _
      apply (test_spec C M states t v ht hcl a b p q hp hq).mpr
      intro x hx hlt
      exact f (b :: x) (by simp [hx]) hlt

variable [DecidableEq Y]

/-- The all-pairs list is constructed by the caller once. -/
def compute (C : Alphabet A) (M : Machine A Y S) (allPairs : List (S × S)) :
    List A → Table S
  | [] => ⟨allPairs, allPairs.filter (fun u => decide (M.out u.1 = M.out u.2)), allPairs⟩
  | a :: v =>
    let t := compute C M allPairs v
    advance C M allPairs t a

theorem compute_valid (C : Alphabet A) (M : Machine A Y S) (states : List S)
    (hcl : ∀ i ∈ states, ∀ a, M.step i a ∈ states) (v : List A) :
    Valid C M states (compute C M (pairs states) v) v := by
  induction v with
  | nil =>
    intro p hp q hq
    simp [compute, mem_pairs, hp, hq, Machine.resp]
  | cons a v ih =>
    exact advance_valid C M states _ v ih hcl a

end PairSearch

variable [DecidableEq S] [DecidableEq Y]

/-- Compute once for a fixed suffix bound, then reuse across candidates. -/
def earlierPairs (C : Alphabet A) (M : Machine A Y S) (states : List S)
    (v : List A) : List (S × S) :=
  let t := PairSearch.compute C M (PairSearch.pairs states) v
  t.shorter.filter (fun u => t.before.contains u)

theorem earlierPairs_spec (C : Alphabet A) (M : Machine A Y S) (states : List S)
    (q r : S) (v : List A) (hq : q ∈ states) (hr : r ∈ states)
    (hcl : ∀ i ∈ states, ∀ a, M.step i a ∈ states) :
    (q,r) ∈ earlierPairs C M states v ↔
    ∀ z, C.code z < C.code v → M.resp q z = M.resp r z := by
  have h := PairSearch.compute_valid C M states hcl v q hq r hr
  simp only [earlierPairs, List.mem_filter, List.contains_iff_mem, h.1, h.2.2]
  constructor
  · rintro ⟨hs,he⟩ z hz
    have hl := C.len_le (Nat.le_of_lt hz)
    rcases Nat.lt_or_eq_of_le hl with hlt | heq
    · exact hs z hlt
    · exact he z heq hz
  · intro f
    exact ⟨fun x hx => f x (C.short hx), fun x _ hlt => f x hlt⟩

def earlierEq (C : Alphabet A) (M : Machine A Y S) (states : List S)
    (q r : S) (v : List A) : Bool :=
  (earlierPairs C M states v).contains (q,r)

theorem earlierEq_spec (C : Alphabet A) (M : Machine A Y S) (states : List S)
    (q r : S) (v : List A) (hq : q ∈ states) (hr : r ∈ states)
    (hcl : ∀ i ∈ states, ∀ a, M.step i a ∈ states) :
    earlierEq C M states q r v = true ↔
    ∀ z, C.code z < C.code v → M.resp q z = M.resp r z := by
  rw [earlierEq, List.contains_iff_mem, earlierPairs_spec C M states q r v hq hr hcl]

end RC
