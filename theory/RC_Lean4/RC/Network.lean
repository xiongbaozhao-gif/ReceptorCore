import RC.Order
import RC.Difference
set_option autoImplicit false

namespace RC.Online
variable {A Y : Type}
abbrev Wd (A : Type) := List A

/-- The public states are precisely the members of names. The default total
    extension permits a uniform type throughout state insertion. -/
structure Net (A Y : Type) where
  names : List (Wd A)
  step : Wd A → A → Wd A
  out : Wd A → Y

def Net.machine (N : Net A Y) : Machine A Y (Wd A) := ⟨N.step,N.out,[]⟩
def Net.reach (N : Net A Y) := run N.step []
def Net.answer (N : Net A Y) := N.machine.eval

structure Valid (C : Alphabet A) (N : Net A Y) : Prop where
  nd : N.names.Nodup
  root : [] ∈ N.names
  closed : ∀ s ∈ N.names, ∀ a, N.step s a ∈ N.names
  down : ∀ s a, C.code (N.step s a) ≤ C.code (s ++ [a])
  access : ∀ s ∈ N.names, N.reach s = s

variable {C : Alphabet A} {N : Net A Y}

theorem Valid.run_mem (h : Valid C N) (t : Wd A) (ht : t ∈ N.names) (z : Wd A) :
    run N.step t z ∈ N.names := by
  induction z generalizing t with
  | nil => exact ht
  | cons b x ih => exact ih _ (h.closed _ ht b)

theorem Valid.reach_mem (h : Valid C N) (z : Wd A) : N.reach z ∈ N.names :=
  h.run_mem _ h.root z

theorem app_mono {x y : Wd A} (h : C.code x ≤ C.code y) (z : Wd A) :
    C.code (x ++ z) ≤ C.code (y ++ z) := by
  rcases Nat.lt_or_eq_of_le h with h'|h'
  · exact Nat.le_of_lt (C.right h' z)
  · rw [C.code_inj h']; exact Nat.le_refl _

theorem down_run (C : Alphabet A) (δ : Wd A → A → Wd A)
    (hd : ∀ s a, C.code (δ s a) ≤ C.code (s ++ [a])) (t z : Wd A) :
    C.code (run δ t z) ≤ C.code (t ++ z) := by
  induction z generalizing t with
  | nil => simp
  | cons b z ih =>
    apply Nat.le_trans (ih (δ t b))
    simpa using app_mono (hd t b) z

theorem Valid.reach_le (h : Valid C N) (z : Wd A) : C.code (N.reach z) ≤ C.code z :=
  down_run C _ h.down [] z

theorem Valid.least (h : Valid C N) {s} (hs : s ∈ N.names) :
    Difference.LeastAccess C.order N.machine s s := by
  refine ⟨h.access _ hs, ?_⟩
  intro u e
  change N.reach u = s at e
  have hl := h.reach_le u
  rw [e] at hl
  exact Nat.not_lt_of_le hl

theorem reach_app (N : Net A Y) (u z : Wd A) :
    N.reach (u ++ z) = run N.step (N.reach u) z := run_append _ _ _ _

theorem answer_app (N : Net A Y) (u z : Wd A) :
    N.answer (u ++ z) = N.machine.resp (N.reach u) z := by
  change N.out (N.reach (u ++ z)) = _
  rw [reach_app]
  rfl

theorem Valid.early (h : Valid C N) {s a} (hs : s ∈ N.names)
    (he : C.code (N.step s a) < C.code (s ++ [a])) :
    s ++ [a] ∉ N.names := by
  intro hm
  have h' := h.access _ hm
  rw [reach_app, h.access s hs] at h'
  exact Nat.ne_of_lt he (congrArg C.code h')

theorem Valid.avoids (h : Valid C N) {s : Wd A} {a : A}
    (he : C.code (N.step s a) < C.code (s ++ [a])) (t : Wd A) (ht : t ∈ N.names) :
    ∀ u z, t = u ++ a :: z → N.reach u ≠ s := by
  intro u z et eu
  have hc := h.access _ ht
  rw [et, reach_app,eu,run_cons] at hc
  have hw := h.reach_le u
  rw [eu] at hw
  have lt := Nat.lt_of_le_of_lt (down_run C _ h.down _ z) (C.right he z)
  rw [hc] at lt
  simp only [List.append_assoc,List.singleton_append] at lt
  exact Nat.not_lt_of_le (app_mono hw (a::z)) lt

variable [DecidableEq A]
def Net.redirect (N : Net A Y) (s : Wd A) (a : A) (r : Wd A) : Net A Y :=
  { N with step := (Difference.redirect N.machine s a r).step }

omit [DecidableEq A] in
theorem agree_on_path (δ δ' : Wd A → A → Wd A) (s : Wd A) (a : A)
    (same : ∀ t b, ¬(t = s ∧ b = a) → δ' t b = δ t b)
    (i x : Wd A) (ha : ∀ u z, x = u ++ a :: z → run δ i u ≠ s) :
    run δ' i x = run δ i x := by
  induction x generalizing i with
  | nil => rfl
  | cons b x ih =>
    have hn : ¬(i = s ∧ b = a) := by
      rintro ⟨rfl,rfl⟩
      exact ha [] x rfl rfl
    rw [run_cons, run_cons, same i b hn]
    apply ih
    intro u z hz
    exact ha (b::u) z (by simp [hz])

theorem Valid.redirect (h : Valid C N) {s : Wd A} {a : A} {r : Wd A}
    (he : C.code (N.step s a) < C.code (s ++ [a])) (hr : r ∈ N.names)
    (hle : C.code r ≤ C.code (s ++ [a])) : Valid C (N.redirect s a r) := by
  refine ⟨h.nd,h.root,?_,?_,?_⟩
  · intro t ht b
    change (if t = s ∧ b = a then r else N.step t b) ∈ N.names
    split
    · exact hr
    · exact h.closed _ ht _
  · intro t b
    change C.code (if t = s ∧ b = a then r else N.step t b) ≤ _
    split
    · rename_i heq
      rw [heq.1,heq.2]; exact hle
    · exact h.down _ _
  · intro t ht
    refine Eq.trans (agree_on_path N.step (N.redirect s a r).step s a ?_ [] t
      (h.avoids he t ht)) (h.access t ht)
    intro u b hu
    exact if_neg hu

/-- Make a fresh row from the old target BEFORE installing the new arrow. -/
def Net.copy (N : Net A Y) (s : Wd A) (a : A) : Net A Y :=
  let p := s ++ [a]
  let q := N.step s a
  { names := p :: N.names
    step := fun t b => if t = p then N.step q b else
      if t = s ∧ b = a then p else N.step t b
    out := fun t => if t = p then N.out q else N.out t }

def collapse (N : Net A Y) (s : Wd A) (a : A) (t : Wd A) :=
  if t = s ++ [a] then N.step s a else t

omit [DecidableEq A] in
theorem shorter (s : Wd A) (a : A) : s ≠ s ++ [a] := by
  intro e
  have h := congrArg List.length e
  simp at h

theorem Valid.copy (h : Valid C N) {s a} (hs : s ∈ N.names)
    (he : C.code (N.step s a) < C.code (s ++ [a])) :
    Valid C (N.copy s a) := by
  have fresh := h.early hs he
  have hq := h.closed _ hs a
  have stepold (t) (ht : t ∈ N.names) (b) :
      (N.copy s a).step t b = if t = s ∧ b = a then s ++ [a] else N.step t b :=
    if_neg (show t ≠ s ++ [a] from fun e => fresh (e ▸ ht))
  have agree (t) :
      ∀ (i : Wd A), i ∈ N.names →
      (∀ u z, t = u ++ a :: z → run N.step i u ≠ s) →
      run (N.copy s a).step i t = run N.step i t := by
    -- Only the path condition is required on subwords.
    suffices ∀ t i, i ∈ N.names →
        (∀ u z, t = u ++ a :: z → run N.step i u ≠ s) →
        run (N.copy s a).step i t = run N.step i t from this t
    intro v i hi hv
    induction v generalizing i with
    | nil => rfl
    | cons b v ih =>
      have hn : ¬(i = s ∧ b = a) := by
        rintro ⟨rfl,rfl⟩
        exact hv [] v rfl rfl
      rw [run_cons,run_cons,stepold _ hi,if_neg hn]
      apply ih _ (h.closed _ hi _)
      intro u z hz
      exact hv (b::u) z (by simp [hz])
  have oldacc (t) (ht : t ∈ N.names) : (N.copy s a).reach t = t :=
    (agree t [] h.root (h.avoids he t ht)).trans (h.access _ ht)
  refine ⟨List.nodup_cons.mpr ⟨fresh,h.nd⟩, List.mem_cons_of_mem _ h.root,?_,?_,?_⟩
  · intro t ht b
    rcases List.mem_cons.mp ht with rfl|ht
    · simp [Net.copy,h.closed _ hq b]
    · rw [stepold t ht]
      split
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h.closed t ht b)
  · intro t b
    by_cases eq : t = s ++ [a]
    · subst t
      simp only [Net.copy,if_true]
      exact Nat.le_trans (h.down _ b) (app_mono (Nat.le_of_lt he) [b])
    · simp only [Net.copy, if_neg eq]
      split
      · rename_i eq'
        rw [eq'.1,eq'.2]; exact Nat.le_refl _
      · exact h.down _ _
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · rw [reach_app, oldacc _ hs, run_cons,run_nil,stepold _ hs,if_pos ⟨rfl,rfl⟩]
    · exact oldacc _ ht


theorem Valid.copy_eq (h : Valid C N) {s a} (hs : s ∈ N.names)
    (he : C.code (N.step s a) < C.code (s ++ [a])) :
    (N.copy s a).answer = N.answer := by
  have fresh := h.early hs he
  let f := collapse N s a
  have stable (t) (ht : t ∈ N.names) : f t = t :=
    if_neg (fun (e : t = s ++ [a]) => fresh (e ▸ ht))
  have commute (i) (hi : i ∈ (N.copy s a).names) (b) :
      f ((N.copy s a).step i b) = N.step (f i) b := by
    rcases List.mem_cons.mp hi with h' | hi
    · subst i
      simp only [f, Net.copy, collapse, if_true]
      exact stable _ (h.closed _ (h.closed s hs a) b)
    · rw [stable _ hi]
      have hn : i ≠ s ++ [a] := fun e => fresh (e ▸ hi)
      simp only [Net.copy, if_neg hn]
      split
      · rename_i e
        rw [e.1,e.2]
        simp [f,collapse]
      · exact stable _ (h.closed _ hi b)
  have hh := h.copy hs he
  have proj (t u) (ht : t ∈ (N.copy s a).names) :
      f (run (N.copy s a).step t u) = run N.step (f t) u := by
    induction u generalizing t with
    | nil => rfl
    | cons b v ih =>
      rw [run_cons,run_cons,ih _ (hh.closed _ ht b),commute _ ht b]
  funext x
  have e := proj [] x hh.root
  rw [stable _ h.root] at e
  change (N.copy s a).out ((N.copy s a).reach x) = N.out (N.reach x)
  rw [← show f ((N.copy s a).reach x) = N.reach x from e]
  simp only [f, Net.copy, collapse]
  split <;> rfl

def Net.relabel (N : Net A Y) (p : Wd A) (y : Y) : Net A Y :=
  { N with out := fun t => if t = p then y else N.out t }

theorem Valid.relabel (h : Valid C N) (p : Wd A) (y : Y) :
    Valid C (N.relabel p y) := ⟨h.nd,h.root,h.closed,h.down,h.access⟩

theorem Valid.relabel_old (h : Valid C N) (p : Wd A) (y : Y)
    {x : Wd A} (hx : C.code x < C.code p) :
    (N.relabel p y).answer x = N.answer x := by
  have hn : N.reach x ≠ p := by
    intro eq
    exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (h.reach_le _) hx) (congrArg C.code eq)
  exact if_neg hn

theorem Valid.relabel_new (h : Valid C N) {p : Wd A} (hp : p ∈ N.names) (y : Y) :
    (N.relabel p y).answer p = y := if_pos (h.access _ hp)

end RC.Online
