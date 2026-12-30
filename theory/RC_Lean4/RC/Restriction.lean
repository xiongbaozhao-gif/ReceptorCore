import RC.Generalization

/-!
Restrict the ambient state type to a finite closed cover of reachable states.
No decidability of the state transition or of the reachable set is assumed.
-/
set_option autoImplicit false
namespace RC
variable {A Y S : Type}

private theorem nodup_of_image {α β : Type} (f : α → β) (xs : List α)
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons] at h
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr
      ⟨fun hm => hx (List.mem_map.mpr ⟨x, hm, rfl⟩), ih hd⟩

theorem attach_nodup (Q : List S) (hd : Q.Nodup) : Q.attach.Nodup := by
  apply nodup_of_image (fun x : {s // s ∈ Q} => id x.val)
  rw [List.attach_map_val, List.map_id]
  exact hd

theorem attach_cover (Q : List S) : ∀ s : {x // x ∈ Q}, s ∈ Q.attach :=
  List.mem_attach Q

/-- The closed restriction. All closure proofs are carried by the new state type. -/
def restrictMachine (M : Machine A Y S) (Q : List S) (hroot : M.root ∈ Q)
    (hcl : ∀ s ∈ Q, ∀ a, M.step s a ∈ Q) : Machine A Y {s // s ∈ Q} where
  root := ⟨M.root, hroot⟩
  step := fun s a => ⟨M.step s.val a, hcl s.val s.property a⟩
  out := fun s => M.out s.val

theorem restrict_run (M : Machine A Y S) (Q : List S) (hroot : M.root ∈ Q)
    (hcl : ∀ s ∈ Q, ∀ a, M.step s a ∈ Q) (p : {s // s ∈ Q}) (w : List A) :
    (run (restrictMachine M Q hroot hcl).step p w).val = run M.step p.val w := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => exact ih ((restrictMachine M Q hroot hcl).step p a)

theorem restrict_resp (M : Machine A Y S) (Q : List S) (hroot : M.root ∈ Q)
    (hcl : ∀ s ∈ Q, ∀ a, M.step s a ∈ Q) (p : {s // s ∈ Q}) (w : List A) :
    (restrictMachine M Q hroot hcl).resp p w = M.resp p.val w :=
  congrArg M.out (restrict_run M Q hroot hcl p w)

theorem restrict_eval (M : Machine A Y S) (Q : List S) (hroot : M.root ∈ Q)
    (hcl : ∀ s ∈ Q, ∀ a, M.step s a ∈ Q) :
    (restrictMachine M Q hroot hcl).eval = M.eval := by
  funext w
  exact restrict_resp M Q hroot hcl ⟨M.root,hroot⟩ w

theorem generalization_on (F : List A → Y) (M : Machine A Y S)
    (classes : List (Behavior F)) (Q : List S) (hc : ∀ c, c ∈ classes)
    (hroot : M.root ∈ Q) (hcl : ∀ s ∈ Q, ∀ a, M.step s a ∈ Q)
    (h : ∀ w : List A, w.length ≤ classes.length + Q.length - 2 → M.eval w = F w) :
    M.eval = F := by
  rw [← restrict_eval M Q hroot hcl]
  apply generalization F _ classes Q.attach hc (attach_cover Q)
  rw [List.length_attach, restrict_eval]
  exact h

theorem generalization_uniform_on (F : List A → Y) (M : Machine A Y S)
    (classes : List (Behavior F)) (Q : List S) (hc : ∀ c, c ∈ classes)
    (hroot : M.root ∈ Q) (hcl : ∀ s ∈ Q, ∀ a, M.step s a ∈ Q)
    (hk : Q.length ≤ classes.length)
    (h : ∀ w : List A, w.length ≤ 2 * classes.length - 2 → M.eval w = F w) :
    M.eval = F := by
  apply generalization_on F M classes Q hc hroot hcl
  intro w hw
  exact h w (by omega)

/-- The size of a closed restriction of any exact realization is at least
the number of pairwise distinct classes. -/
theorem quotient_minimal_on (F : List A → Y) (M : Machine A Y S)
    (classes : List (Behavior F)) (Q : List S) (hd : classes.Nodup)
    (hroot : M.root ∈ Q) (hcl : ∀ s ∈ Q, ∀ a, M.step s a ∈ Q)
    (hfit : M.eval = F) : classes.length ≤ Q.length := by
  have h := quotient_minimal F (restrictMachine M Q hroot hcl) classes Q.attach hd
    ((restrict_eval M Q hroot hcl).trans hfit) (attach_cover Q)
  rwa [List.length_attach] at h

theorem separated_minimal_on (F : List A → Y) (D : List A → Prop)
    (M : Machine A Y S) (reps : List (List A)) (Q : List S)
    (hnd : reps.Nodup)
    (hsep : ∀ p ∈ reps, ∀ q ∈ reps, p ≠ q →
      ∃ z, D (p ++ z) ∧ D (q ++ z) ∧ F (p ++ z) ≠ F (q ++ z))
    (hfit : ∀ x, D x → M.eval x = F x)
    (hroot : M.root ∈ Q) (hcl : ∀ s ∈ Q, ∀ a, M.step s a ∈ Q) :
    reps.length ≤ Q.length := by
  have h := separated_minimal F D (restrictMachine M Q hroot hcl) reps Q.attach
    hnd hsep (by rw [restrict_eval]; exact hfit) (attach_cover Q)
  rwa [List.length_attach] at h

end RC
