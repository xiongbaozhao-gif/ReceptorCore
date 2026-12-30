import RC.Stream

/-! Effects of a completed repair, including a chain of state insertions.
    Only paths in the original machine determine membership in U_s. -/
set_option autoImplicit false
namespace RC.Online
variable {A Y : Type} {C : Alphabet A} {F : Wd A → Y}
  {N R : Net A Y} {e : Cut A} {w u : Wd A} {n : Nat}

/-- The original destination is excluded by a pair of observed terminal answers. -/
theorem Change.changed (hc : Change C F N R w e) (h : Valid C N) :
    R.step e.s e.a ≠ N.step e.s e.a :=
  hc.result.correct.excludes (t := (e.s,e.a,N.step e.s e.a))
    (hc.result.inc _ hc.source) (hc.result.inc _ (h.closed _ hc.source _)) hc.blocked

/-- Exactly one cell of the old transition table changes, even if a repair
    builds several new states. The old output table is unchanged. -/
theorem Change.only_edge (hc : Change C F N R w e) (h : Valid C N) :
    (∀ i ∈ N.names, ∀ b, R.step i b ≠ N.step i b ↔ i = e.s ∧ b = e.a) ∧
    (∀ i ∈ N.names, R.out i = N.out i) := by
  refine ⟨?_,hc.result.localOut⟩
  intro i hi b
  constructor
  · intro hn
    exact Classical.byContradiction (fun hne => hn (hc.result.localStep i hi b hne))
  · rintro ⟨rfl,rfl⟩
    exact hc.changed h

/-- Induction is restricted to old states. No assumption about outgoing
    transitions of the newly created states is used. -/
theorem Change.safe_reach (hc : Change C F N R w e) (h : Valid C N)
    (hu : Difference.SafeAccess N.machine e.s e.a u) : R.reach u = e.s := by
  have same (x i : Wd A) (hi : i ∈ N.names)
      (ha : ∀ p z, x = p ++ e.a :: z → run N.step i p ≠ e.s) :
      run R.step i x = run N.step i x := by
    induction x generalizing i with
    | nil => rfl
    | cons b x ih =>
      have miss : ¬(i = e.s ∧ b = e.a) := by
        rintro ⟨rfl,rfl⟩
        exact ha [] x rfl rfl
      rw [run_cons,run_cons,hc.result.localStep i hi b miss]
      apply ih _ (h.closed _ hi b)
      intro p z hz
      exact ha (b :: p) z (by simp [hz])
  exact (same u [] h.root hu.2).trans hu.1

/-- Every continuation after a safe access agrees with the corresponding
    continuation after the canonical name, separately on each machine. -/
theorem Change.shared_paths (hc : Change C F N R w e) (h : Valid C N)
    (hu : Difference.SafeAccess N.machine e.s e.a u) (z : Wd A) :
    R.answer ((u ++ [e.a]) ++ z) = R.answer ((e.s ++ [e.a]) ++ z) ∧
    N.answer ((u ++ [e.a]) ++ z) = N.answer ((e.s ++ [e.a]) ++ z) := by
  have newAccess := hc.result.correct.valid.access _ (hc.result.inc _ hc.source)
  have oldAccess : N.reach u = e.s := hu.1
  constructor
  · simp only [List.append_assoc,answer_app,hc.safe_reach h hu,newAccess]
  · simp only [List.append_assoc,answer_app,oldAccess,h.access _ hc.source]

/-- Section 07. The safe prefix need not itself be an observed word.
    Its earlier continuations retain the old answers and the requested
    continuation receives the newly supplied label. -/
theorem Change.transfer (hc : Change C F N R w e)
    (h : Correct C F n N) (hw : C.code w = n+1)
    (hu : Difference.SafeAccess N.machine e.s e.a u) :
    (∀ z, C.code z < C.code e.v →
       R.answer ((u ++ [e.a]) ++ z) = N.answer ((u ++ [e.a]) ++ z)) ∧
    R.answer ((u ++ [e.a]) ++ e.v) = F w := by
  constructor
  · intro z hz
    have lt := C.left hz (e.s ++ [e.a])
    rw [←hc.factor] at lt
    obtain ⟨hr,hn⟩ := hc.shared_paths h.valid hu z
    rw [hr,hn,hc.result.correct.fit _ (Nat.le_of_lt lt),h.fit _ (by omega)]
  · rw [(hc.shared_paths h.valid hu e.v).1,←hc.factor]
    exact hc.result.correct.fit _ (Nat.le_refl _)

/-- A true shared correction requires only equality of the two target
    answers at the tested continuation, not agreement on every suffix. -/
theorem Change.shared_correction (hc : Change C F N R w e)
    (h : Correct C F n N) (hw : C.code w = n+1) (wrong : N.answer w ≠ F w)
    (hu : Difference.SafeAccess N.machine e.s e.a u)
    (target : F ((u ++ [e.a]) ++ e.v) = F w) :
    N.answer ((u ++ [e.a]) ++ e.v) ≠ F ((u ++ [e.a]) ++ e.v) ∧
    R.answer ((u ++ [e.a]) ++ e.v) = F ((u ++ [e.a]) ++ e.v) := by
  rw [target, (hc.shared_paths h.valid hu e.v).2, ←hc.factor]
  exact ⟨wrong, (hc.transfer h hw hu).2⟩

/-- An elementary fact about the first successful test on a sorted list. -/
private theorem least_found (C : Alphabet A) (xs : List (Wd A)) (test : Wd A → Bool)
    {r t : Wd A} (hit : (xs.mergeSort
      (fun p q => decide (C.code p ≤ C.code q))).find? test = some r)
    (ht : t ∈ xs) (ok : test t = true) : C.code r ≤ C.code t := by
  let cmp := fun p q : Wd A => decide (C.code p ≤ C.code q)
  have trans : ∀ i j k, cmp i j = true → cmp j k = true → cmp i k = true := by
    simp only [cmp, decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have total : ∀ i j, (cmp i j || cmp j i) = true := by
    simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
    exact fun i j => Nat.le_total _ _
  have sorted := List.sorted_mergeSort (le := cmp) trans total xs
  have mem : t ∈ xs.mergeSort cmp := List.mem_mergeSort.mpr ht
  obtain ⟨_,left,right,eq,bad⟩ := List.find?_eq_some_iff_append.mp hit
  change xs.mergeSort cmp = _ at eq
  rw [eq] at sorted mem
  rcases List.mem_append.mp mem with hl | hr
  · have hn := bad _ hl
    simp [ok] at hn
  · rcases List.mem_cons.mp hr with hr | hr
    · rw [hr]; exact Nat.le_refl _
    · have hrt := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 t hr
      exact of_decide_eq_true hrt

variable [DecidableEq A] [DecidableEq Y]
  {s v r : Wd A} {a : A} {y : Y}

/-- The executable selector chooses the least code of *all* valid
    destinations, independently of the original order of the state list. -/
theorem choose_least (h : Valid C N) (hs : s ∈ N.names)
    (hit : choose C N s a v y = some r) :
    Candidate C N s a v y r ∧
    ∀ t, Candidate C N s a v y t → C.code r ≤ C.code t := by
  refine ⟨choose_some h hs hit, ?_⟩
  intro t ht
  unfold choose at hit
  apply least_found C N.names _ hit ht.1
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem]
  exact ⟨⟨ht.2.1,ht.2.2.1⟩,
    (earlierPairs_spec C N.machine N.names t (N.step s a) v ht.1
      (h.closed _ hs _) h.closed).mpr ht.2.2.2⟩

/-- Conversely, any least valid candidate is exactly the returned one. -/
theorem choose_iff_least (h : Valid C N) (hs : s ∈ N.names) :
    choose C N s a v y = some r ↔
    Candidate C N s a v y r ∧
    ∀ t, Candidate C N s a v y t → C.code r ≤ C.code t := by
  refine ⟨choose_least h hs, ?_⟩
  rintro ⟨hr,hm⟩
  cases hit : choose C N s a v y with
  | none => exact False.elim (choose_none h hs hit r hr)
  | some t =>
    obtain ⟨ht,hle⟩ := choose_least h hs hit
    exact congrArg some (C.code_inj (Nat.le_antisymm (hle _ hr) (hm _ ht)))

end RC.Online
