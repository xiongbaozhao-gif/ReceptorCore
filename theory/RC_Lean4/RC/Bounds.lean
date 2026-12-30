import RC.Stream
set_option autoImplicit false

namespace RC.Online
variable {A Y : Type} [DecidableEq A] [DecidableEq Y]
variable (C : Alphabet A) (F : Wd A → Y)

/-- These quantities are for the proof and are never passed to the learner. -/
def mistakes : Nat → Nat
  | 0 => 0
  | j+1 =>
    let w := C.decode (j+1)
    if (train C F j).answer w = F w then mistakes j else mistakes j + 1

def tickets : Nat → List (Ticket A)
  | 0 => []
  | j+1 =>
    let w := C.decode (j+1)
    let N := train C F j
    if N.answer w = F w then tickets j else
    match seek N [] w with
    | none => tickets j
    | some e => (e.s, e.a, N.step e.s e.a) :: tickets j

def births : Nat → Nat
  | 0 => 0
  | j+1 => births j + ((train C F (j+1)).names.length - (train C F j).names.length)

theorem cumulative_growth (n : Nat) :
    births C F n + 1 = (train C F n).names.length := by
  induction n with
  | zero => rfl
  | succ j ih =>
    have le := length_of_embedding (train C F j).names (train C F (j+1)).names id
      (theorem_three C F j).valid.nd (train_inclusion C F j) (fun _ _ _ _ eq => eq)
    rw [births]
    omega

theorem ticket_invariant (n : Nat) :
    (tickets C F n).length = mistakes C F n ∧
    (tickets C F n).Nodup ∧
    ∀ t ∈ tickets C F n, t.1 ∈ (train C F n).names ∧
       t.2.2 ∈ (train C F n).names ∧ Blocked C F n t := by
  induction n with
  | zero => simp [tickets, mistakes]
  | succ j ih =>
    obtain ⟨hl,hn,hb⟩ := ih
    have inc := train_inclusion C F j
    have older : ∀ t ∈ tickets C F j, t.1 ∈ (train C F (j+1)).names ∧
        t.2.2 ∈ (train C F (j+1)).names ∧ Blocked C F (j+1) t := by
      intro t ht
      obtain ⟨s,q,b⟩ := hb t ht
      exact ⟨inc _ s, inc _ q, b.next⟩
    rw [tickets, mistakes]
    by_cases good : (train C F j).answer (C.decode (j+1)) = F (C.decode (j+1))
    · rw [if_pos good, if_pos good]
      exact ⟨hl,hn,older⟩
    · have ok := theorem_three C F j
      obtain ⟨e,hcut,hchg⟩ := update_error ok (C.code_decode (j+1)) good
      rw [if_neg good, if_neg good,hcut]
      have hr := hchg.blocked
      rw [C.code_decode] at hr
      have src := hchg.source
      have dest := ok.valid.closed _ src e.a
      refine ⟨by simp [hl], List.nodup_cons.mpr ⟨?_, hn⟩, ?_⟩
      · intro ht
        have b := hb _ ht
        exact ok.excludes b.1 b.2.1 b.2.2 rfl
      · intro t ht
        rcases List.mem_cons.mp ht with eq|ht'
        · subst t
          exact ⟨inc _ src,inc _ dest,hr⟩
        · exact older _ ht'

theorem error_bound (n : Nat) :
    mistakes C F n ≤ C.size * (train C F n).names.length * ((train C F n).names.length - 1) := by
  obtain ⟨hl,nd,cert⟩ := ticket_invariant C F n
  have h := theorem_three C F n
  rw [←hl]
  apply charge_bound _ _ _ _ nd h.valid.closed
  intro t ht
  obtain ⟨s,q,b⟩ := cert _ ht
  exact ⟨s,C.complete _,q,h.excludes s q b⟩

/-- Every finite prefix has the same, target-dependent size and mistake budget. -/
theorem growth_and_errors (classes : List (Behavior F)) (hc : ∀ c, c ∈ classes) (n : Nat) :
    births C F n ≤ classes.length - 1 ∧
    mistakes C F n ≤ C.size * classes.length * (classes.length - 1) := by
  have h := (theorem_three C F n).le_classes classes hc
  have hcumul := cumulative_growth C F n
  exact ⟨by omega, Nat.le_trans (error_bound C F n) (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ h) (Nat.sub_le_sub_right h 1))⟩

/-- A cutoff is used only for the guarantee, never supplied to train. -/
def cutoff (k : Nat) := C.beginAt ((2*k - 2) + 1) - 1

theorem all_lengths (classes : List (Behavior F)) (hc : ∀ c, c ∈ classes)
    (n : Nat) (hn : cutoff C classes.length ≤ n) :
    (train C F n).answer = F := by
  have h := theorem_three C F n
  apply generalization_uniform_on F (train C F n).machine classes (train C F n).names hc
    h.valid.root h.valid.closed (h.le_classes classes hc)
  intro w hw
  apply h.fit
  have h1 := Nat.lt_of_lt_of_le (C.bounds w).2 (C.begin_mono (Nat.succ_le_succ hw))
  unfold cutoff at hn
  change C.code w < C.beginAt ((2 * classes.length - 2) + 1) at h1
  omega

theorem permanent (classes : List (Behavior F)) (hc : ∀ c, c ∈ classes)
    (n : Nat) (hn : cutoff C classes.length ≤ n) :
    train C F (n+1) = train C F n ∧
    mistakes C F (n+1) = mistakes C F n ∧ births C F (n+1) = births C F n := by
  have e := all_lengths C F classes hc n hn
  have stab : train C F (n+1) = train C F n := by
    simp only [train, update, e, if_true]
  exact ⟨stab, by simp [mistakes,e], by rw [births,stab]; omega⟩

theorem final_size (classes : List (Behavior F)) (hc : ∀ c, c ∈ classes)
    (hd : classes.Nodup) (n : Nat) (hn : cutoff C classes.length ≤ n) :
    (train C F n).names.length = classes.length := by
  have h := theorem_three C F n
  exact Nat.le_antisymm (h.le_classes classes hc)
    (quotient_minimal_on F (train C F n).machine classes _ hd h.valid.root h.valid.closed
      (all_lengths C F classes hc n hn))

end RC.Online
