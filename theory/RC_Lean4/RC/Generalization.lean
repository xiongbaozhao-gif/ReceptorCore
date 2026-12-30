import RC.Core

/-!
Behavioral quotients and global generalization.
The cardinality arguments use explicit lists.  Upper bounds need only a
cover, not an assumption that the supplied list has no duplicates.
-/
set_option autoImplicit false
namespace RC
variable {A Y S T : Type}

/-- An injection on the entries of a duplicate-free list into a list cover. -/
theorem length_of_embedding {α β : Type} (xs : List α) (ys : List β)
    (f : α → β) (hnd : xs.Nodup) (hmem : ∀ x ∈ xs, f x ∈ ys)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (hmem a (by simp))
    obtain ⟨ha, hd⟩ := List.nodup_cons.mp hnd
    have hm : ∀ x ∈ xs, f x ∈ l ++ r := by
      intro x hx
      have hx' : x ∈ a :: xs := List.mem_cons.mpr (Or.inr hx)
      have hn : f x ≠ f a := by
        intro he
        exact ha ((hinj x hx' a (by simp) he) ▸ hx)
      have hy := hmem x hx'
      simpa only [List.mem_append, List.mem_cons, hn, false_or] using hy
    have hi := ih (l ++ r) hd hm (by
      intro x hx y hy
      exact hinj x (List.mem_cons.mpr (Or.inr hx)) y (List.mem_cons.mpr (Or.inr hy)))
    simp only [List.length_append, List.length_cons] at hi ⊢
    omega

/-- Equal reached states give identical outputs under every common suffix. -/
theorem suffix_eq_of_state_eq (M : Machine A Y S) {p q : List A}
    (h : run M.step M.root p = run M.step M.root q) (z : List A) :
    M.eval (p ++ z) = M.eval (q ++ z) := by
  unfold Machine.eval Machine.resp
  rw [run_append, run_append, h]

/-- Pairwise observed separating suffixes lower-bound the states of *any*
machine compatible with the observed answers, including after rewiring. -/
theorem separated_minimal (F : List A → Y) (D : List A → Prop)
    (M : Machine A Y S) (reps : List (List A)) (states : List S)
    (hnd : reps.Nodup)
    (hsep : ∀ p ∈ reps, ∀ q ∈ reps, p ≠ q →
      ∃ z, D (p ++ z) ∧ D (q ++ z) ∧ F (p ++ z) ≠ F (q ++ z))
    (hfit : ∀ x, D x → M.eval x = F x)
    (hcover : ∀ s, s ∈ states) : reps.length ≤ states.length := by
  apply length_of_embedding reps states (run M.step M.root) hnd (fun _ _ => hcover _)
  intro p hp q hq he
  apply Classical.byContradiction
  intro hn
  obtain ⟨z, hpz, hqz, hdiff⟩ := hsep p hp q hq hn
  exact hdiff ((hfit _ hpz).symm.trans ((suffix_eq_of_state_eq M he z).trans (hfit _ hqz)))

/-- Equality of all future responses. -/
def FutureEq (F : List A → Y) (p q : List A) : Prop :=
  ∀ z, F (p ++ z) = F (q ++ z)

def futureSetoid (F : List A → Y) : Setoid (List A) where
  r := FutureEq F
  iseqv := {
    refl := fun _ _ => rfl
    symm := fun h z => (h z).symm
    trans := fun h g z => (h z).trans (g z) }

abbrev Behavior (F : List A → Y) := Quotient (futureSetoid F)

def behaviorClass (F : List A → Y) (p : List A) : Behavior F :=
  Quotient.mk (futureSetoid F) p

theorem behaviorClass_eq_iff (F : List A → Y) (p q : List A) :
    behaviorClass F p = behaviorClass F q ↔ FutureEq F p q :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem future_step (F : List A → Y) {p q : List A} (h : FutureEq F p q) (a : A) :
    FutureEq F (p ++ [a]) (q ++ [a]) := by
  intro z
  simpa [List.append_assoc] using h (a :: z)

/-- The future-response quotient itself is a deterministic output machine. -/
def quotientMachine (F : List A → Y) : Machine A Y (Behavior F) where
  step := fun t a => Quotient.lift (s := futureSetoid F) (fun p => behaviorClass F (p ++ [a]))
    (fun p q h => (behaviorClass_eq_iff F _ _).mpr (future_step F (p:=p) (q:=q) h a)) t
  out := Quotient.lift F (by
    intro p q h
    change FutureEq F p q at h
    simpa using h [])
  root := behaviorClass F []

theorem quotient_resp (F : List A → Y) (p w : List A) :
    (quotientMachine F).resp (behaviorClass F p) w = F (p ++ w) := by
  induction w generalizing p with
  | nil =>
    change F p = F (p ++ [])
    simp
  | cons a w ih =>
    change (quotientMachine F).resp (behaviorClass F (p ++ [a])) w = _
    rw [ih]
    simp

theorem quotient_exact (F : List A → Y) : (quotientMachine F).eval = F := by
  funext w
  exact quotient_resp F [] w

/-- Together with quotient_exact this gives minimality for every finite
enumeration of the behavioral quotient. A subset of classes also suffices
for the lower bound. -/
theorem quotient_minimal (F : List A → Y) (M : Machine A Y S)
    (classes : List (Behavior F)) (states : List S)
    (hnd : classes.Nodup) (hfit : M.eval = F) (hcover : ∀ s, s ∈ states) :
    classes.length ≤ states.length := by
  let rep : Behavior F → List A := fun c => Classical.choose (Quotient.exists_rep c)
  have hrep : ∀ c, behaviorClass F (rep c) = c :=
    fun c => Classical.choose_spec (Quotient.exists_rep c)
  apply length_of_embedding classes states (fun c => run M.step M.root (rep c))
    hnd (fun _ _ => hcover _)
  intro p _ q _ he
  have h : FutureEq F (rep p) (rep q) := by
    intro z
    have hx := suffix_eq_of_state_eq M he z
    rw [hfit] at hx
    exact hx
  exact (hrep p).symm.trans (((behaviorClass_eq_iff F _ _).mpr h).trans (hrep q))

/-- Equivalence at depth d, including the empty continuation. -/
def DepthAgree (M : Machine A Y S) (d : Nat) (p q : S) : Prop :=
  ∀ w : List A, w.length ≤ d → M.resp p w = M.resp q w

/-- The one-step refinement identity. -/
theorem depth_step (M : Machine A Y S) (d : Nat) (p q : S) :
    DepthAgree M (d+1) p q ↔
      M.out p = M.out q ∧ ∀ a, DepthAgree M d (M.step p a) (M.step q a) := by
  constructor
  · intro h
    refine ⟨h [] (Nat.zero_le _), ?_⟩
    intro a z hz
    exact h (a :: z) (Nat.succ_le_succ hz)
  · rintro ⟨he, h⟩ w hw
    cases w with
    | nil => exact he
    | cons a z => exact h a z (Nat.le_of_succ_le_succ hw)

/-- A list containing at most one member per depth class. -/
private def RepsAt (M : Machine A Y S) (d : Nat) (xs : List S) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, DepthAgree M d x y → x = y

private theorem add_rep (M : Machine A Y S) (d : Nat) (xs : List S)
    (hn : xs.Nodup) (hd : RepsAt M d xs) (p : S)
    (hf : ∀ x ∈ xs, ¬ DepthAgree M d p x) :
    (p :: xs).Nodup ∧ RepsAt M d (p :: xs) := by
  constructor
  · exact List.nodup_cons.mpr ⟨fun h => hf p h (fun _ _ => rfl), hn⟩
  · intro x hxin y hyin he
    rcases List.mem_cons.mp hxin with rfl | hx
    · rcases List.mem_cons.mp hyin with rfl | hy
      · rfl
      · exact False.elim (hf y hy he)
    · rcases List.mem_cons.mp hyin with rfl | hy
      · exact False.elim (hf x hx (fun w hw => (he w hw).symm))
      · exact hd x hx y hy he

/-- If w is a shortest distinguishing word, there are at least |w|+2
distinct depth-|w| classes. On stripping the first letter, the remaining
suffix is again shortest for the two successor states. The old list can
represent at most one of the new classes of the original two states. -/
private theorem shortest_reps (M : Machine A Y S) (p q : S) (w : List A)
    (hbad : M.resp p w ≠ M.resp q w)
    (hpre : ∀ v : List A, v.length < w.length → M.resp p v = M.resp q v) :
    ∃ xs : List S, xs.length = w.length + 2 ∧ xs.Nodup ∧ RepsAt M w.length xs := by
  induction w generalizing p q with
  | nil =>
    refine ⟨[p,q], rfl, add_rep M 0 [q] (by simp) ?_ p ?_⟩
    · intro x hx y hy _
      simp only [List.mem_singleton] at hx hy
      exact hx.trans hy.symm
    · intro x hx he
      have hxq : x = q := by simpa using hx
      subst x
      exact hbad (he [] (Nat.le_refl 0))
  | cons a w ih =>
    have hs : ∀ v : List A, v.length < w.length →
        M.resp (M.step p a) v = M.resp (M.step q a) v :=
      fun v hv => hpre (a :: v) (Nat.succ_lt_succ hv)
    obtain ⟨xs, hxlen, hxnd, hxr⟩ := ih (M.step p a) (M.step q a) hbad hs
    have hpq : DepthAgree M w.length p q :=
      fun v hv => hpre v (Nat.lt_succ_of_le hv)
    have hxr' : RepsAt M (w.length+1) xs := by
      intro x hx y hy he
      exact hxr x hx y hy (fun v hv => he v (Nat.le_succ_of_le hv))
    have extend (r : S) (hf : ∀ x ∈ xs, ¬ DepthAgree M (w.length+1) r x) :
        ∃ ys : List S, ys.length = (a :: w).length + 2 ∧
          ys.Nodup ∧ RepsAt M (a :: w).length ys := by
      refine ⟨r :: xs, ?_, add_rep M _ xs hxnd hxr' r hf⟩
      simp only [List.length_cons, hxlen]
    by_cases hp : ∃ x ∈ xs, DepthAgree M (w.length+1) p x
    · obtain ⟨x, hx, hpx⟩ := hp
      apply extend q
      intro y hy hqy
      have he : x = y := by
        apply hxr x hx y hy
        intro v hv
        have hv' := Nat.le_succ_of_le hv
        exact (hpx v hv').symm.trans ((hpq v hv).trans (hqy v hv'))
      subst y
      exact hbad ((hpx (a :: w) (Nat.le_refl _)).trans
        (hqy (a :: w) (Nat.le_refl _)).symm)
    · exact extend p (fun x hx he => hp ⟨x, hx, he⟩)

private theorem shortest_aux (P : List A → Prop) (n : Nat)
    (hex : ∃ x : List A, x.length ≤ n ∧ P x) :
    ∃ x : List A, P x ∧ ∀ z : List A, z.length < x.length → ¬ P z := by
  induction n with
  | zero =>
    obtain ⟨x, hx, hpx⟩ := hex
    exact ⟨x, hpx, fun z hz => by omega⟩
  | succ n ih =>
    by_cases h : ∃ x : List A, x.length ≤ n ∧ P x
    · exact ih h
    · obtain ⟨x, hx, hpx⟩ := hex
      exact ⟨x, hpx, fun z hz hpz => h ⟨z, by omega, hpz⟩⟩

/-- Any distinguishable pair in a machine covered by L states is already
distinguished by a suffix of length at most L-2. -/
theorem distinguishing_bound (M : Machine A Y S) (states : List S)
    (hcover : ∀ s, s ∈ states) (p q : S)
    (hex : ∃ x, M.resp p x ≠ M.resp q x) :
    ∃ x : List A, x.length ≤ states.length - 2 ∧ M.resp p x ≠ M.resp q x := by
  obtain ⟨x, hx⟩ := hex
  obtain ⟨w, hw, hearly⟩ := shortest_aux (fun z => M.resp p z ≠ M.resp q z)
    x.length ⟨x, Nat.le_refl _, hx⟩
  obtain ⟨xs, hlen, hnd, _⟩ := shortest_reps M p q w hw
    (fun z hz => Classical.byContradiction (hearly z hz))
  have hle := length_of_embedding xs states id hnd (fun _ _ => hcover _)
    (fun _ _ _ _ e => e)
  exact ⟨w, by omega, hw⟩

/-- Disjoint union, with a common input alphabet and output type. -/
def joinedMachine (M : Machine A Y S) (N : Machine A Y T) :
    Machine A Y (Sum S T) where
  step := fun s a => match s with
    | .inl p => .inl (M.step p a)
    | .inr q => .inr (N.step q a)
  out := fun s => match s with
    | .inl p => M.out p
    | .inr q => N.out q
  root := .inl M.root

theorem joined_left (M : Machine A Y S) (N : Machine A Y T) (p : S) (w : List A) :
    (joinedMachine M N).resp (.inl p) w = M.resp p w := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => exact ih (M.step p a)

theorem joined_right (M : Machine A Y S) (N : Machine A Y T) (q : T) (w : List A) :
    (joinedMachine M N).resp (.inr q) w = N.resp q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (N.step q a)

/-- Agreement of two explicitly covered machines up to the sum-minus-two
threshold implies equality of their entire input-output functions. -/
theorem machines_agree (M : Machine A Y S) (N : Machine A Y T)
    (left : List S) (right : List T)
    (hleft : ∀ s, s ∈ left) (hright : ∀ t, t ∈ right)
    (h : ∀ w : List A, w.length ≤ left.length + right.length - 2 →
       M.eval w = N.eval w) : M.eval = N.eval := by
  let states : List (Sum S T) := left.map Sum.inl ++ right.map Sum.inr
  have cover : ∀ s, s ∈ states := by
    intro s
    cases s with
    | inl p => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p, hleft p, rfl⟩))
    | inr q => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨q, hright q, rfl⟩))
  have hl : states.length = left.length + right.length := by
    simp [states]
  funext w
  apply Classical.byContradiction
  intro hne
  have hn : (joinedMachine M N).resp (.inl M.root) w ≠
      (joinedMachine M N).resp (.inr N.root) w := by
    rw [joined_left, joined_right]
    exact hne
  obtain ⟨z, hz, hdiff⟩ := distinguishing_bound (joinedMachine M N) states
    cover (.inl M.root) (.inr N.root) ⟨w, hn⟩
  rw [joined_left, joined_right] at hdiff
  rw [hl] at hz
  exact hdiff (h z hz)

/-- Theorem 4: K quotient classes and k candidate states.
No upper bound is assumed on the eventual test word length. -/
theorem generalization (F : List A → Y) (M : Machine A Y S)
    (classes : List (Behavior F)) (states : List S)
    (hc : ∀ c, c ∈ classes) (hs : ∀ s, s ∈ states)
    (h : ∀ w : List A, w.length ≤ classes.length + states.length - 2 →
      M.eval w = F w) : M.eval = F := by
  have he : (quotientMachine F).eval = M.eval := by
    apply machines_agree (quotientMachine F) M classes states hc hs
    intro w hw
    rw [quotient_exact]
    exact (h w hw).symm
  exact he.symm.trans (quotient_exact F)

/-- Uniform depth 2K-2 when the candidate has at most K states. -/
theorem generalization_uniform (F : List A → Y) (M : Machine A Y S)
    (classes : List (Behavior F)) (states : List S)
    (hc : ∀ c, c ∈ classes) (hs : ∀ s, s ∈ states)
    (hk : states.length ≤ classes.length)
    (h : ∀ w : List A, w.length ≤ 2 * classes.length - 2 →
      M.eval w = F w) : M.eval = F := by
  apply generalization F M classes states hc hs
  intro w hw
  exact h w (by omega)

end RC
