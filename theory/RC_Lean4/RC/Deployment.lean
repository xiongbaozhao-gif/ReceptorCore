import RC.Bounds
import RC.Physical
import RC.Transfer

/-!
Combine the certificates on exactly the network constructed by the learner.
In particular the unbounded word type used for indexing never counts as
a finite implementation. We restrict it to the explicit list of live names.
-/
set_option autoImplicit false
namespace RC.Online
variable {A Y : Type} [DecidableEq A] [DecidableEq Y]

variable (C : Alphabet A) (F : Wd A → Y) (n : Nat)
abbrev namesAt := (train C F n).names
abbrev Live := {i // i ∈ namesAt C F n}
def deployed : Machine A Y (Live C F n) :=
  restrictMachine (train C F n).machine (namesAt C F n)
     (theorem_three C F n).valid.root (theorem_three C F n).valid.closed

theorem deployed_eval : (deployed C F n).eval = (train C F n).answer :=
  restrict_eval (train C F n).machine _ _ _

theorem taught (x : Wd A) (hx : C.code x ≤ n) : (deployed C F n).eval x = F x := by
  rw [deployed_eval]
  exact (theorem_three C F n).fit _ hx

/-- Existence at k and a lower bound for every consistent rival, with
no assumption on the competitor's encoding or training procedure. -/
theorem minimum :
    let k := (namesAt C F n).length
    ((namesAt C F n).attach.length = k ∧ (namesAt C F n).attach.Nodup ∧
      (∀ s : Live C F n, s ∈ (namesAt C F n).attach) ∧
      ∀ x, C.code x ≤ n → (deployed C F n).eval x = F x) ∧
    (∀ {S : Type} (M : Machine A Y S) (Q : List S),
      M.root ∈ Q → (∀ i ∈ Q, ∀ a, M.step i a ∈ Q) →
      (∀ x, C.code x ≤ n → M.eval x = F x) → k ≤ Q.length) := by
  have h := theorem_three C F n
  refine ⟨⟨List.length_attach,attach_nodup _ h.valid.nd,attach_cover _,taught C F n⟩,?_⟩
  intro S M Q hr hc he
  exact separated_minimal_on F (fun x => C.code x ≤ n) M _ _ h.valid.nd
    h.separated he hr hc

open RC.Physical

def H (x : Wd A) : Vec (Live C F n) :=
  run (step (namesAt C F n).attach (deployed C F n).step)
    (phi (deployed C F n).root) x

def Wins (x : Wd A) (label : Y) : Prop :=
  let L := (namesAt C F n).attach
  let R := readout L (deployed C F n).out
  ∀ y, y ≠ label → unitCloser L (R label) (R y) (H C F n x)

theorem deployed_correct (x : Wd A) :
    H C F n x = phi (run (deployed C F n).step (deployed C F n).root x) ∧
    Wins C F n x ((deployed C F n).eval x) :=
  (physical_realization (deployed C F n) (namesAt C F n).attach
    (attach_nodup _ (theorem_three C F n).valid.nd)
    (attach_cover _)).2.2.2 x

/-- The concrete W+D RC wins on all taught words. -/
theorem no_forgetting (x : Wd A) (hx : C.code x ≤ n) : Wins C F n x (F x) := by
  have h := (deployed_correct C F n x).2
  rw [taught C F n x hx] at h
  exact h

/-- All four theorems combined, at any decoding horizon n. The class enumeration
is required solely by this bound, never by the training program. -/
theorem certified (classes : List (Behavior F)) (hc : ∀ c, c ∈ classes)
    (hd : classes.Nodup) :
    let k := (namesAt C F n).length
    let K := classes.length
    let L := (namesAt C F n).attach
    k ≤ K ∧
    (nodes L).length = k + 1 ∧ (nodes L).Nodup ∧ (∀ i, i ∈ nodes L) ∧
    (∀ x, C.code x ≤ n → Wins C F n x (F x)) ∧
    births C F n ≤ K - 1 ∧ mistakes C F n ≤ C.size * K * (K - 1) ∧
    (cutoff C K ≤ n →
      (∀ x, Wins C F n x (F x)) ∧ k = K ∧ train C F (n+1) = train C F n) := by
  have h := theorem_three C F n
  have b := growth_and_errors C F classes hc n
  refine ⟨h.le_classes classes hc, by rw [nodes_length,List.length_attach],
    nodes_nodup _ (attach_nodup _ h.valid.nd),
    nodes_complete _ (attach_cover _), no_forgetting C F n, b.1, b.2, ?_⟩
  intro hn
  refine ⟨?_,final_size C F classes hc hd n hn,(permanent C F classes hc n hn).1⟩
  intro x
  have hw := (deployed_correct C F n x).2
  rw [deployed_eval, all_lengths C F classes hc n hn] at hw
  exact hw

end RC.Online
