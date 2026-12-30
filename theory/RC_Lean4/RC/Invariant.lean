import RC.Learner
set_option autoImplicit false
namespace RC.Online
variable {A Y : Type}

/-- A certificate separates a representative from *every* earlier word.
It may mention the current target before the machine has been repaired. -/
def DistinctBefore (C : Alphabet A) (F : Wd A → Y) (n : Nat) (p : Wd A) : Prop :=
  ∀ u, C.code u < C.code p → ∃ z,
    C.code (p ++ z) ≤ n ∧ C.code (u ++ z) ≤ n ∧ F (p ++ z) ≠ F (u ++ z)

structure Base (C : Alphabet A) (F : Wd A → Y) (n : Nat) (N : Net A Y) : Prop where
  valid : Valid C N
  seen : ∀ t ∈ N.names, C.code t ≤ n
  sep : ∀ t ∈ N.names, DistinctBefore C F n t

structure Correct (C : Alphabet A) (F : Wd A → Y) (n : Nat) (N : Net A Y) : Prop
    extends Base C F n N where
  fit : ∀ u, C.code u ≤ n → N.answer u = F u

structure Pending (C : Alphabet A) (F : Wd A → Y) (w : Wd A) (N : Net A Y) : Prop
    extends Base C F (C.code w) N where
  old : ∀ u, C.code u < C.code w → N.answer u = F u
  wrong : N.answer w ≠ F w

variable {C : Alphabet A} {F : Wd A → Y} {N : Net A Y} {s v w : Wd A}
  {a : A} {n : Nat}

theorem Base.next (h : Base C F n N) {m} (hm : n ≤ m) : Base C F m N := by
  refine ⟨h.valid, fun t ht => Nat.le_trans (h.seen _ ht) hm, ?_⟩
  intro t ht x hx
  obtain ⟨z,ha,hb,hd⟩ := h.sep _ ht x hx
  exact ⟨z,Nat.le_trans ha hm,Nat.le_trans hb hm,hd⟩

theorem initial_ok (C : Alphabet A) (F : Wd A → Y) :
    Correct C F 0 (initial A (F [])) := by
  have hv : Valid C (initial A (F [])) := by
    refine ⟨by simp [initial],by simp [initial],?_,?_,?_⟩
    · simp [initial]
    · exact fun s a => Nat.zero_le _
    · intro s hs
      simp [initial] at hs
      subst s
      rfl
  refine ⟨⟨hv,?_,?_⟩,?_⟩
  · simp [initial, Alphabet.code]
  · intro t ht u hu
    simp [initial] at ht
    simp [ht, Alphabet.code] at hu
  · intro u hu
    have hu' : u = [] := C.code_inj (Nat.eq_zero_of_le_zero hu)
    subst u
    rfl

theorem finish {N : Net A Y} (h : Base C F (C.code w) N)
    (old : ∀ x, C.code x < C.code w → N.answer x = F x)
    (now : N.answer w = F w) : Correct C F (C.code w) N := by
  refine ⟨h,?_⟩
  intro u hu
  rcases Nat.lt_or_eq_of_le hu with hl|he
  · exact old u hl
  · rw [C.code_inj he]
    exact now

theorem at_edge (ha : N.reach s = s) (a : A) (z : Wd A) :
    N.answer ((s ++ [a]) ++ z) = N.machine.resp (N.step s a) z := by
  rw [answer_app,reach_app,ha]
  rfl

/-- Key proof. If no tested destination works, no earlier word can
stand for the new prefix in ANY deterministic machine fitting this segment. -/
theorem split_certificate (h : Pending C F w N) (hs : s ∈ N.names)
    (hw : w = (s ++ [a]) ++ v)
    (miss : ∀ r, ¬Candidate C N s a v (F w) r) :
    DistinctBefore C F (C.code w) (s ++ [a]) := by
  intro u hu
  have hr := h.valid.reach_mem u
  have he := Nat.lt_of_le_of_lt (h.valid.reach_le u) hu
  have huv : C.code (u ++ v) < C.code w := hw ▸ C.right hu v
  by_cases good : ∀ z, C.code z < C.code v →
      N.machine.resp (N.reach u) z = N.machine.resp (N.step s a) z
  · refine ⟨v,by rw [hw]; exact Nat.le_refl _,Nat.le_of_lt huv,?_⟩
    intro hf
    apply miss (N.reach u)
    refine ⟨hr,he,?_,good⟩
    rw [←answer_app, h.old _ huv, ← hf, ← hw]
  · apply Classical.byContradiction
    intro hsep
    apply good
    intro z hz
    have hp : C.code ((s ++ [a]) ++ z) < C.code w := by rw [hw]; exact C.left hz _
    have hz' := Nat.lt_trans (C.right hu z) hp
    rw [←answer_app, ←at_edge (h.valid.access s hs) a z, h.old _ hz',h.old _ hp]
    exact Classical.byContradiction (fun heq =>
      hsep ⟨z,Nat.le_of_lt hp,Nat.le_of_lt hz', Ne.symm heq⟩)

variable [DecidableEq A]

theorem Pending.afterCopy (h : Pending C F w N) (hs : s ∈ N.names)
    (he : C.code (N.step s a) < C.code (s ++ [a]))
    (hw : w = (s ++ [a]) ++ v)
    (miss : ∀ r, ¬Candidate C N s a v (F w) r) :
    Pending C F w (N.copy s a) := by
  have inv := h.valid.copy_eq hs he
  refine ⟨⟨h.valid.copy hs he,?_,?_⟩,?_,?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with et|ht'
    · rw [et,hw,C.app (s ++ [a]) v]
      have hm := Nat.mul_le_mul_left (C.code (s++[a]))
        (show 1 ≤ C.size ^ v.length from Nat.pow_pos C.pos)
      rw [Nat.mul_one] at hm
      omega
    · exact h.seen t ht'
  · intro t ht
    rcases List.mem_cons.mp ht with et|ht'
    · rw [et]
      exact split_certificate h hs hw miss
    · exact h.sep _ ht'
  · rw [inv]; exact h.old
  · rw [inv]; exact h.wrong

theorem Pending.withDestination (h : Pending C F w N) (hs : s ∈ N.names)
    (he : C.code (N.step s a) < C.code (s ++ [a]))
    (hw : w = (s ++ [a]) ++ v)
    {r} (hit : Candidate C N s a v (F w) r) :
    Correct C F (C.code w) (N.redirect s a r) := by
  obtain ⟨hr,le,hy,hinv⟩ := hit
  have hnew := h.valid.redirect he hr (Nat.le_of_lt le)
  have hin : Difference.Invisible C.order N.machine s a r v := hinv
  have H := (Difference.local_inverse (h.valid.least hs) a r v (F w)).mpr ⟨hin,hy⟩
  have e : w = s ++ a :: v := by simpa using hw
  apply finish (N:=N.redirect s a r) ⟨hnew, h.seen, h.sep⟩
  · intro u hu
    have hlt : C.order.lt u (s ++ a :: v) := e ▸ hu
    exact (H.1 _ hlt).trans (h.old _ hu)
  · change (Difference.redirect N.machine s a r).eval w = _
    exact (congrArg (Difference.redirect N.machine s a r).eval e).trans H.2

theorem Pending.terminal (h : Pending C F w N) (hw : w ∈ N.names) :
    Correct C F (C.code w) (N.relabel w (F w)) := by
  apply finish (N:=N.relabel w (F w)) ⟨h.valid.relabel _ _, h.seen, h.sep⟩
  · intro u hu
    exact (h.valid.relabel_old w _ hu).trans (h.old _ hu)
  · exact h.valid.relabel_new hw _

end RC.Online
