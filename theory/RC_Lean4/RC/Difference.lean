import RC.Core

/-! Exact output changes under a shared transition edit.
    No bound on word length, number of visits, or size of the state type. -/
set_option autoImplicit false
namespace RC.Difference
variable {A Y S : Type}

/-- All cuts at a letter. The accumulated prefix is kept in forward order. -/
def cutsFrom (u : List A) : List A → List (List A × A × List A)
  | [] => []
  | b :: z => (u,b,z) :: cutsFrom (u ++ [b]) z

def cuts (w : List A) := cutsFrom [] w

theorem cuts_length (w : List A) : (cuts w).length = w.length := by
  suffices ∀ u : List A, (cutsFrom u w).length = w.length from this []
  induction w with
  | nil => intro u; rfl
  | cons b z ih => intro u; simp [cutsFrom, ih]

private theorem mem_cutsFrom (u w x : List A) (b : A) (z : List A) :
    (x,b,z) ∈ cutsFrom u w ↔
    ∃ t, x = u ++ t ∧ w = t ++ b :: z := by
  induction w generalizing u with
  | nil =>
    constructor
    · simp [cutsFrom]
    · rintro ⟨t, _, he⟩
      cases t <;> cases he
  | cons a w ih =>
    rw [cutsFrom, List.mem_cons, ih]
    constructor
    · rintro (he | ⟨t,hx,hw⟩)
      · cases he
        exact ⟨[], by simp, rfl⟩
      · exact ⟨a :: t, by simpa [List.append_assoc] using hx, by simp [hw]⟩
    · rintro ⟨_ | ⟨c,t⟩, hx, hw⟩
      · simp only [List.append_nil] at hx
        cases hw
        exact Or.inl (by simp [hx])
      · simp only [List.cons_append, List.cons.injEq] at hw
        exact Or.inr ⟨t, by simpa [List.append_assoc, hw.1] using hx, hw.2⟩

theorem mem_cuts (w u : List A) (a : A) (z : List A) :
    (u,a,z) ∈ cuts w ↔ w = u ++ a :: z := by
  simp [cuts, mem_cutsFrom]

section General
variable {B : Type} [Zero B] [Add B] [Sub B]

/-- New dynamics to the cut, one changed step, old dynamics on the suffix. -/
def increment (δ δ' : S → A → S) (R : S → B) (t : S)
    (p : List A × A × List A) : B :=
  let h := run δ' t p.1
  R (run δ (δ' h p.2.1) p.2.2) - R (run δ (δ h p.2.1) p.2.2)

/-- (6). The two algebraic laws suffice for scalar or vector differences. -/
theorem telescoping (δ δ' : S → A → S) (R : S → B) (t : S) (w : List A)
    (hz : ∀ x : B, x - x = 0)
    (hs : ∀ x y z : B, (y - x) + (z - y) = z - x) :
    R (run δ' t w) - R (run δ t w) =
      ((cuts w).map (increment δ δ' R t)).sum := by
  suffices ∀ u : List A,
      R (run δ' (run δ' t u) w) - R (run δ (run δ' t u) w) =
        ((cutsFrom u w).map (increment δ δ' R t)).sum from this []
  induction w with
  | nil => intro u; simp [cutsFrom, hz]
  | cons b z ih =>
    intro u
    rw [cutsFrom, List.map_cons, List.sum_cons, ← ih, run_append]
    exact (hs _ _ _).symm

end General

variable [DecidableEq A] [DecidableEq S]

/-- Change exactly one transition, leaving root and output map unchanged. -/
def redirect (M : Machine A Y S) (s : S) (a : A) (r : S) : Machine A Y S :=
  { M with step := fun t b => if t = s ∧ b = a then r else M.step t b }

@[simp] theorem redirect_hit (M : Machine A Y S) (s : S) (a : A) (r : S) :
    (redirect M s a r).step s a = r := by simp [redirect]

theorem redirect_miss (M : Machine A Y S) (s : S) (a : A) (r t : S) (b : A)
    (h : ¬(t = s ∧ b = a)) :
    (redirect M s a r).step t b = M.step t b := if_neg h

section Expansion
variable {B : Type} [Zero B] [Add B] [Sub B]

/-- The indicator uses the actual new prefix, including any revisits. -/
def edgeTerm (M : Machine A Y S) (s : S) (a : A) (r : S) (φ : Y → B)
    (p : List A × A × List A) : B :=
  if run (redirect M s a r).step M.root p.1 = s ∧ p.2.1 = a then
    φ (M.resp r p.2.2) - φ (M.resp (M.step s a) p.2.2)
  else 0

/-- Lemma 2, (7), in an arbitrary output encoding. -/
theorem edge_expansion (M : Machine A Y S) (s : S) (a : A) (r : S)
    (φ : Y → B) (w : List A)
    (hz : ∀ x : B, x - x = 0)
    (hs : ∀ x y z : B, (y - x) + (z - y) = z - x) :
    φ ((redirect M s a r).eval w) - φ (M.eval w) =
      ((cuts w).map (edgeTerm M s a r φ)).sum := by
  refine (telescoping M.step (redirect M s a r).step (fun x => φ (M.out x))
    M.root w hz hs).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨u,b,z⟩ _
  let t := run (redirect M s a r).step M.root u
  change φ (M.resp ((redirect M s a r).step t b) z) - φ (M.resp (M.step t b) z) =
    if t = s ∧ b = a then φ (M.resp r z) - φ (M.resp (M.step s a) z) else 0
  by_cases h : t = s ∧ b = a
  · rw [if_pos h, h.1, h.2, redirect_hit]
  · rw [if_neg h, redirect_miss M s a r t b h, hz]

end Expansion

def hot [DecidableEq Y] (y x : Y) : Int := if x = y then 1 else 0

/-- The independent coordinates of the exact one-hot vector identity. -/
theorem edge_expansion_hot [DecidableEq Y] (M : Machine A Y S) (s : S)
    (a : A) (r : S) (w : List A) (y : Y) :
    hot y ((redirect M s a r).eval w) - hot y (M.eval w) =
      ((cuts w).map (edgeTerm M s a r (hot y))).sum :=
  edge_expansion M s a r (hot y) w Int.sub_self (by intros; omega)

/-- The old run reaches the source without yet traversing the edited edge. -/
def SafeAccess (M : Machine A Y S) (s : S) (a : A) (u : List A) : Prop :=
  run M.step M.root u = s ∧
  ∀ x z, u = x ++ a :: z → run M.step M.root x ≠ s

/-- The name α is a least access word in the old machine. -/
def LeastAccess (O : WordOrder A) (M : Machine A Y S) (s : S)
    (α : List A) : Prop :=
  run M.step M.root α = s ∧
  ∀ u, run M.step M.root u = s → ¬ O.lt u α

/-- The response form of membership in the dynamic null space. -/
def Invisible (O : WordOrder A) (M : Machine A Y S) (s : S)
    (a : A) (r : S) (v : List A) : Prop :=
  ∀ z, O.lt z v → M.resp r z = M.resp (M.step s a) z

variable {M : Machine A Y S} {s r : S} {a : A} {O : WordOrder A}
  {α u v : List A}

omit [DecidableEq A] [DecidableEq S] in
theorem least_safe (hα : LeastAccess O M s α) (a : A) :
    SafeAccess M s a α := by
  refine ⟨hα.1, ?_⟩
  intro x z hx hs
  apply hα.2 x hs
  apply O.short
  rw [hx]
  simp

private theorem clean_run (M : Machine A Y S) (s : S) (a : A) (r t : S)
    (u : List A) (h : ∀ x z, u = x ++ a :: z → run M.step t x ≠ s) :
    run (redirect M s a r).step t u = run M.step t u := by
  induction u generalizing t with
  | nil => rfl
  | cons b u ih =>
    have hm : ¬(t = s ∧ b = a) := by
      rintro ⟨ht, rfl⟩
      exact h [] u rfl ht
    rw [run_cons, run_cons, redirect_miss M s a r t b hm]
    apply ih
    intro x z hx
    exact h (b :: x) z (by simp [hx])

omit [DecidableEq A] [DecidableEq S] in
theorem old_at_source (hu : SafeAccess M s a u) (z : List A) :
    M.eval (u ++ a :: z) = M.resp (M.step s a) z := by
  unfold Machine.eval Machine.resp
  rw [run_append, hu.1, run_cons]

theorem new_at_source (hu : SafeAccess M s a u) (r : S) (z : List A) :
    (redirect M s a r).eval (u ++ a :: z) = (redirect M s a r).resp r z := by
  change (redirect M s a r).out (run (redirect M s a r).step M.root
    (u ++ a :: z)) = _
  rw [run_append, clean_run M s a r M.root u hu.2, hu.1, run_cons, redirect_hit]
  rfl

/-- If the answers differ, isolate the first traversal. Its suffix must
    still distinguish a new continuation from the corresponding old one. -/
private theorem change_cut (M : Machine A Y S) (s : S) (a : A) (r t : S)
    (w : List A) (h : (redirect M s a r).resp t w ≠ M.resp t w) :
    ∃ x z, w = x ++ a :: z ∧ run M.step t x = s ∧
      (redirect M s a r).resp r z ≠ M.resp (M.step s a) z := by
  induction w generalizing t with
  | nil => exact False.elim (h rfl)
  | cons b w ih =>
    change (redirect M s a r).resp ((redirect M s a r).step t b) w ≠
      M.resp (M.step t b) w at h
    by_cases hm : t = s ∧ b = a
    · rw [hm.1, hm.2, redirect_hit] at h
      exact ⟨[], w, by simp [hm.2], hm.1, h⟩
    · rw [redirect_miss M s a r t b hm] at h
      obtain ⟨x,z,hx,hs,hd⟩ := ih _ h
      exact ⟨b :: x, z, by simp [hx], hs, hd⟩

/-- Later visits cannot alter the answer on a suffix if all strictly
    shorter continuations agree in the old machine. -/
theorem stable_suffix (t : S) (x : List A)
    (h : ∀ z : List A, z.length < x.length →
      M.resp r z = M.resp (M.step s a) z) :
    (redirect M s a r).resp t x = M.resp t x := by
  induction x generalizing t with
  | nil => rfl
  | cons b z ih =>
    change (redirect M s a r).resp ((redirect M s a r).step t b) z =
      M.resp (M.step t b) z
    rw [ih _ (by intro y hy; exact h y (by simp; omega))]
    by_cases hm : t = s ∧ b = a
    · rw [hm.1, hm.2, redirect_hit]
      exact h z (by simp)
    · rw [redirect_miss M s a r t b hm]

/-- The empty distinguishing set case of Theorem 2. -/
theorem no_divergence (h : ∀ z, M.resp r z = M.resp (M.step s a) z) :
    (redirect M s a r).eval = M.eval := by
  funext w
  exact stable_suffix M.root w (s := s) (a := a) (r := r) (fun z _ => h z)

private theorem short_agreement (h : Invisible O M s a r v) (z : List A)
    (hz : O.lt z v) : (redirect M s a r).resp r z = M.resp (M.step s a) z :=
  (stable_suffix r z (s := s) (a := a) (r := r)
    (fun x hx => h x (O.trans (O.short hx) hz))).trans (h z hz)

/-- Corollary 2.2, (10). All prefixes in the set U_s are covered. -/
theorem multiple_tasks (h : Invisible O M s a r v) (hu : SafeAccess M s a u) :
    (∀ z, O.lt z v →
      (redirect M s a r).eval (u ++ a :: z) = M.eval (u ++ a :: z)) ∧
    (redirect M s a r).eval (u ++ a :: v) = M.resp r v := by
  constructor
  · intro z hz
    rw [new_at_source hu, old_at_source hu]
    exact short_agreement h z hz
  · rw [new_at_source hu]
    exact stable_suffix r v (s := s) (a := a) (r := r)
      (fun z hz => h z (O.short hz))

/-- Equal-length tasks share one edit. After all shorter suffixes are
    protected, the simultaneous target tests are necessary and sufficient. -/
theorem equal_length_tasks {J : Type} (n : Nat)
    (h : ∀ x : List A, x.length < n → M.resp r x = M.resp (M.step s a) x)
    (pre tail : J → List A) (y : J → Y)
    (hp : ∀ j, SafeAccess M s a (pre j))
    (hl : ∀ j, (tail j).length = n) :
    ((∀ j, (redirect M s a r).eval (pre j ++ a :: tail j) = y j) ↔
      ∀ j, M.resp r (tail j) = y j) ∧
    (∀ (u x : List A), SafeAccess M s a u → x.length < n →
      (redirect M s a r).eval (u ++ a :: x) = M.eval (u ++ a :: x)) := by
  have hs (x : List A) (hx : x.length ≤ n) :
      (redirect M s a r).resp r x = M.resp r x :=
    stable_suffix r x (s := s) (a := a) (r := r)
      (fun z hz => h z (Nat.lt_of_lt_of_le hz hx))
  have he (j : J) :
      (redirect M s a r).eval (pre j ++ a :: tail j) = M.resp r (tail j) :=
    (new_at_source (hp j) r _).trans (hs _ (Nat.le_of_eq (hl j)))
  constructor
  · exact ⟨fun h₁ j => (he j).symm.trans (h₁ j),
           fun h₂ j => (he j).trans (h₂ j)⟩
  · intro u x hu hx
    rw [new_at_source hu, old_at_source hu, hs x (Nat.le_of_lt hx), h x hx]

omit [DecidableEq A] [DecidableEq S] in
/-- A word strictly below the proposed first change leaves a strictly
    earlier suffix after any old first traversal of the edited edge. -/
private theorem earlier_tail (hα : LeastAccess O M s α) {x z : List A}
    (hx : run M.step M.root x = s)
    (hw : O.lt (x ++ a :: z) (α ++ a :: v)) : O.lt z v := by
  have h : O.lt (α ++ a :: z) (α ++ a :: v) := by
    rcases O.total α x with h | h | h
    · exact O.trans (O.append_right h (a :: z)) hw
    · simpa [h] using hw
    · exact False.elim (hα.2 x hx h)
  rcases O.total z v with hz | hz | hz
  · exact hz
  · subst z
    exact False.elim (O.irrefl _ h)
  · have hr : O.lt (α ++ a :: v) (α ++ a :: z) := by
      simpa [List.append_assoc] using O.append_left hz (α ++ [a])
    exact False.elim (O.irrefl _ (O.trans h hr))

theorem preserve_earlier (hα : LeastAccess O M s α)
    (h : Invisible O M s a r v) :
    ∀ x, O.lt x (α ++ a :: v) →
      (redirect M s a r).eval x = M.eval x := by
  intro x hx
  apply Classical.byContradiction
  intro hne
  obtain ⟨p,z,hx',hp,hd⟩ := change_cut M s a r M.root x hne
  rw [hx'] at hx
  exact hd (short_agreement h z (earlier_tail hα hp hx))

/-- The first mismatch includes the complete earlier agreement statement. -/
def FirstMismatch (O : WordOrder A) (f g : List A → Y) (v : List A) : Prop :=
  f v ≠ g v ∧ ∀ z, O.lt z v → f z = g z

/-- Theorem 2, (8). A least distinguishing suffix determines both the
    least changed input and its exact new output. -/
theorem first_divergence (hα : LeastAccess O M s α)
    (hv : FirstMismatch O (M.resp r) (M.resp (M.step s a)) v) :
    FirstMismatch O (redirect M s a r).eval M.eval (α ++ a :: v) ∧
    (redirect M s a r).eval (α ++ a :: v) = M.resp r v := by
  have hi : Invisible O M s a r v := hv.2
  have hu := least_safe hα a
  have hn := (multiple_tasks hi hu).2
  refine ⟨⟨?_, preserve_earlier hα hi⟩, hn⟩
  rw [hn, old_at_source hu]
  exact hv.1

omit [DecidableEq A] [DecidableEq S] in
private theorem exists_least (O : WordOrder A) (P : List A → Prop)
    (h : ∃ x, P x) : ∃ x, P x ∧ ∀ z, O.lt z x → ¬ P z := by
  obtain ⟨x,hx⟩ := h
  suffices ∀ u, P u → ∃ t, P t ∧ ∀ z, O.lt z t → ¬ P z from this x hx
  intro u
  refine O.wf.induction (C := fun u => P u →
    ∃ t, P t ∧ ∀ z, O.lt z t → ¬ P z) u ?_
  intro t ih ht
  by_cases he : ∃ z, O.lt z t ∧ P z
  · obtain ⟨z,hz,hp⟩ := he
    exact ih z hz hp
  · exact ⟨t, ht, fun z hz hp => he ⟨z,hz,hp⟩⟩

/-- No minimality witnesses need to be supplied by the caller. -/
theorem first_divergence_exists (O : WordOrder A)
    (reach : ∃ u, run M.step M.root u = s)
    (sep : ∃ v, M.resp r v ≠ M.resp (M.step s a) v) :
    ∃ α v, LeastAccess O M s α ∧
      FirstMismatch O (M.resp r) (M.resp (M.step s a)) v ∧
      FirstMismatch O (redirect M s a r).eval M.eval (α ++ a :: v) ∧
      (redirect M s a r).eval (α ++ a :: v) = M.resp r v := by
  obtain ⟨α,hα,hmin⟩ := exists_least O _ reach
  obtain ⟨v,hv,hfirst⟩ := exists_least O _ sep
  have ha : LeastAccess O M s α :=
    ⟨hα, fun x hx hl => hmin x hl hx⟩
  have he : FirstMismatch O (M.resp r) (M.resp (M.step s a)) v :=
    ⟨hv, fun z hz => Classical.byContradiction (hfirst z hz)⟩
  exact ⟨α,v,ha,he,first_divergence ha he⟩

/-- Corollary 2.1, (9), in the language of terminal labels. This form also
    covers the degenerate request to keep the old label at the new word. -/
theorem local_inverse (hα : LeastAccess O M s α) (a : A) (r : S)
    (v : List A) (y : Y) :
    ((∀ x, O.lt x (α ++ a :: v) → (redirect M s a r).eval x = M.eval x) ∧
      (redirect M s a r).eval (α ++ a :: v) = y) ↔
    Invisible O M s a r v ∧ M.resp r v = y := by
  have hu := least_safe hα a
  constructor
  · rintro ⟨hp,hy⟩
    have hi : Invisible O M s a r v := by
      intro z
      refine O.wf.induction (C := fun z => O.lt z v →
        M.resp r z = M.resp (M.step s a) z) z ?_
      intro z ih hz
      have he := hp (α ++ a :: z) (by
        simpa [List.append_assoc] using O.append_left hz (α ++ [a]))
      rw [new_at_source hu, old_at_source hu] at he
      have hs : (redirect M s a r).resp r z = M.resp r z :=
        stable_suffix r z (s := s) (a := a) (r := r)
          (fun t ht => ih t (O.short ht) (O.trans (O.short ht) hz))
      exact hs.symm.trans he
    exact ⟨hi, (multiple_tasks hi hu).2.symm.trans hy⟩
  · rintro ⟨hi,hy⟩
    exact ⟨preserve_earlier hα hi, (multiple_tasks hi hu).2.trans hy⟩

section Coordinates
variable [DecidableEq Y]

/-- The coordinate of BT_z(e_r-e_q) in class c. -/
def edgeCode (M : Machine A Y S) (s : S) (a : A) (r : S)
    (z : List A) (c : Y) : Int :=
  hot c (M.resp r z) - hot c (M.resp (M.step s a) z)

omit [DecidableEq A] [DecidableEq S] in
private theorem hot_ext {x y : Y} (h : ∀ c, hot c x = hot c y) : x = y := by
  by_cases e : x = y
  · exact e
  · have he := h y
    simp [hot, e] at he

/-- Corollary 2.1 in explicit one-hot coordinates. The first family of
    equations is the intersection of all earlier response kernels. -/
theorem local_inverse_hot (hα : LeastAccess O M s α) (a : A) (r : S)
    (v : List A) (y : Y) :
    ((∀ x, O.lt x (α ++ a :: v) → (redirect M s a r).eval x = M.eval x) ∧
      (redirect M s a r).eval (α ++ a :: v) = y) ↔
    (∀ z, O.lt z v → ∀ c, edgeCode M s a r z c = 0) ∧
    (∀ c, edgeCode M s a r v c = hot c y - hot c (M.eval (α ++ a :: v))) := by
  rw [local_inverse hα, old_at_source (least_safe hα a)]
  constructor
  · rintro ⟨hi,hy⟩
    constructor
    · intro z hz c
      simp [edgeCode, hi z hz]
    · intro c
      simp [edgeCode, hy]
  · rintro ⟨hi,hy⟩
    constructor
    · intro z hz
      apply hot_ext
      intro c
      have he := hi z hz c
      unfold edgeCode at he
      omega
    · apply hot_ext
      intro c
      have he := hy c
      unfold edgeCode at he
      omega
end Coordinates
end RC.Difference
