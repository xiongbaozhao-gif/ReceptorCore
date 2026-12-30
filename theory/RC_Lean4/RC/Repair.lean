import RC.Invariant
set_option autoImplicit false
namespace RC.Online
variable {A Y : Type} {C : Alphabet A} {F : Wd A → Y} {N : Net A Y}
  {w s v : Wd A} {a : A}

/-- One original row may change at precisely one symbol, even after many clones. -/
structure Repaired (C : Alphabet A) (F : Wd A → Y) (N : Net A Y)
    (w s : Wd A) (a : A) (v : Wd A) (R : Net A Y) : Prop where
  correct : Correct C F (C.code w) R
  inc : ∀ i ∈ N.names, i ∈ R.names
  localStep : ∀ i ∈ N.names, ∀ b, ¬(i = s ∧ b = a) → R.step i b = N.step i b
  localOut : ∀ i ∈ N.names, R.out i = N.out i
  size : R.names.length ≤ N.names.length + v.length + 1

variable [DecidableEq A] [DecidableEq Y]

theorem repair_correct (h : Pending C F w N) (hs : s ∈ N.names)
    (he : C.code (N.step s a) < C.code (s ++ [a]))
    (hw : w = (s ++ [a]) ++ v) :
    Repaired C F N w s a v (repair C (F w) N s a v) := by
  induction v generalizing N s a with
  | nil =>
    rw [repair]
    split
    · rename_i r hit
      refine ⟨h.withDestination hs he hw (choose_some h.valid hs hit), fun _ ht => ht,
        fun _ _ _ hm => if_neg hm, fun _ _ => rfl, ?_⟩
      simp only [Net.redirect]
      omega
    · rename_i miss
      have h' := h.afterCopy hs he hw (choose_none h.valid hs miss)
      have fresh := h.valid.early hs he
      have ne (i) (hi : i ∈ N.names) : i ≠ s ++ [a] := fun e => fresh (e ▸ hi)
      have hp : s ++ [a] ∈ (N.copy s a).names := List.mem_cons_self
      have cstep (i) (hi : i ∈ N.names) (b) (hm : ¬(i = s ∧ b = a)) :
          (N.copy s a).step i b = N.step i b := by
        simp only [Net.copy, if_neg (ne i hi), if_neg hm]
      have cout (i) (hi : i ∈ N.names) : (N.copy s a).out i = N.out i :=
        if_neg (ne i hi)
      have hw' : w = s ++ [a] := by simpa using hw
      clear hw
      subst w
      refine ⟨h'.terminal hp, fun _ ht => List.mem_cons_of_mem _ ht, cstep, ?_,?_⟩
      · intro i hi
        exact (if_neg (ne i hi) : ((N.copy s a).relabel (s++[a]) (F (s++[a]))).out i =
          (N.copy s a).out i).trans (cout _ hi)
      · simp [Net.relabel,Net.copy]
  | cons b t ih =>
    rw [repair]
    split
    · rename_i r hit
      refine ⟨h.withDestination hs he hw (choose_some h.valid hs hit), fun _ ht => ht,
        fun _ _ _ hm => if_neg hm, fun _ _ => rfl, ?_⟩
      simp only [Net.redirect]
      omega
    · rename_i miss
      have h' := h.afterCopy hs he hw (choose_none h.valid hs miss)
      have fresh := h.valid.early hs he
      have ne (i) (hi : i ∈ N.names) : i ≠ s ++ [a] := fun e => fresh (e ▸ hi)
      have hp : s ++ [a] ∈ (N.copy s a).names := List.mem_cons_self
      have cstep (i) (hi : i ∈ N.names) (b) (hm : ¬(i = s ∧ b = a)) :
          (N.copy s a).step i b = N.step i b := by
        simp only [Net.copy, if_neg (ne i hi), if_neg hm]
      have cout (i) (hi : i ∈ N.names) : (N.copy s a).out i = N.out i :=
        if_neg (ne i hi)

      have hc : C.code ((N.copy s a).step (s++[a]) b) < C.code ((s++[a]) ++ [b]) := by
        simp only [Net.copy, if_true]
        exact Nat.lt_of_le_of_lt (h.valid.down _ b) (C.right he [b])
      have hw' : w = ((s++[a]) ++ [b]) ++ t := by simpa using hw
      have tail := ih h' hp hc hw'
      refine ⟨tail.correct,fun _ hi => tail.inc _ (List.mem_cons_of_mem _ hi),?_,?_,?_⟩
      · intro j hj d hd
        exact (tail.localStep j (List.mem_cons_of_mem _ hj) d
          (fun hh => ne _ hj hh.1)).trans (cstep j hj d hd)
      · intro j hj
        exact (tail.localOut j (List.mem_cons_of_mem _ hj)).trans (cout _ hj)
      · have hl := tail.size
        simp only [Net.copy,List.length_cons] at hl ⊢
        omega
end RC.Online
