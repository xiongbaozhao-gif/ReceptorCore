import Risk
import RC.Generalization

/-! Legal continuations, evidence and the identification claim of §4.5.4.
An illegal continuation is distinct from every legal output, including
silence. The output type may itself already contain a silence marker. -/
set_option autoImplicit false
noncomputable section
namespace RC.Restricted
variable {A Y S : Type}
section Legal
variable (legal : List A → Prop) (F : List A → Y)

def Compatible (p q : List A) : Prop :=
  (∀ z, legal (p ++ z) ↔ legal (q ++ z)) ∧
  ∀ z, legal (p ++ z) → F (p ++ z) = F (q ++ z)

variable [DecidablePred legal]

def extended (w : List A) : Option Y := if legal w then some (F w) else none

theorem legal_iff (p q : List A) :
    Compatible legal F p q ↔ FutureEq (extended legal F) p q := by
  constructor
  · rintro ⟨l,e⟩ z
    by_cases h : legal (p ++ z)
    · simp only [extended,if_pos h,if_pos ((l z).mp h),e z h]
    · simp only [extended,if_neg h,if_neg (mt (l z).mpr h)]
  · intro ext
    have l (z : List A) : legal (p ++ z) ↔ legal (q ++ z) := by
      have e := ext z
      by_cases hp : legal (p ++ z) <;> by_cases hq : legal (q ++ z) <;>
        simp_all only [extended,hp,hq,if_true,if_false,reduceCtorEq,not_false_eq_true,
          iff_self,not_true_eq_false,false_iff,true_iff]
    refine ⟨l,?_⟩
    intro z hz
    have e := ext z
    rw [extended,extended,if_pos hz,if_pos ((l z).mp hz)] at e
    exact Option.some.inj e

theorem class_iff (p q : List A) :
    behaviorClass (extended legal F) p = behaviorClass (extended legal F) q ↔
      Compatible legal F p q :=
  (behaviorClass_eq_iff _ _ _).trans (legal_iff _ _ _ _).symm

omit [DecidablePred legal] in
theorem equivalence : Equivalence (Compatible legal F) := by
  refine ⟨fun _ => ⟨fun _ => Iff.rfl,fun _ _ => rfl⟩,?_,?_⟩
  · intro p q h
    exact ⟨fun z => (h.1 z).symm, fun z hz => (h.2 z ((h.1 z).mpr hz)).symm⟩
  · intro p q r h k
    exact ⟨fun z => (h.1 z).trans (k.1 z),
      fun z hz => (h.2 z hz).trans (k.2 z ((h.1 z).mp hz))⟩

omit [DecidablePred legal] in
theorem append_compatible {p q : List A} (h : Compatible legal F p q) (a : A) :
    Compatible legal F (p ++ [a]) (q ++ [a]) := by
  constructor
  · intro z
    simpa [List.append_assoc] using h.1 (a :: z)
  · intro z
    simpa [List.append_assoc] using h.2 (a :: z)

theorem quotient_read (p z : List A) (hz : legal (p ++ z)) :
    (quotientMachine (extended legal F)).resp (behaviorClass (extended legal F) p) z =
      some (F (p ++ z)) := by
  rw [quotient_resp,extended,if_pos hz]

omit [DecidablePred legal] in
theorem distinguish (M : Machine A Y S) (ok : ∀ w, legal w → M.eval w = F w)
    {p q z : List A} (hp : legal (p ++ z)) (hq : legal (q ++ z))
    (d : F (p ++ z) ≠ F (q ++ z)) :
    run M.step M.root p ≠ run M.step M.root q := by
  intro e
  apply d
  rw [← ok _ hp, ← ok _ hq]
  exact suffix_eq_of_state_eq M e z

end Legal

section Counterexample
/-- A three-word supervised set. No pair of observed continuations gives
different answers at the empty word and the one-letter history. -/
def shown (a : A) (w : List A) : Prop := w = [] ∨ w = [a] ∨ w = [a,a,a]

def outcome (w : List A) : Bool := decide (w.length = 3)

theorem no_direct_witness (a : A) :
    shown a [] ∧ shown a [a] ∧ outcome ([] : List A) = outcome [a] ∧
    ∀ z, shown a ([] ++ z) → shown a ([a] ++ z) →
      outcome ([] ++ z) = outcome ([a] ++ z) := by
  refine ⟨Or.inl rfl,Or.inr (Or.inl rfl),rfl,?_⟩
  intro z hz hw
  rw [List.nil_append] at hz
  rcases hz with rfl|rfl|rfl
  · rfl
  · simp [shown] at hw
  · simp [shown] at hw

/-- Merging would force a self-loop, which contradicts the last label. -/
theorem merge_impossible (a : A) (M : Machine A Bool S)
    (ok : ∀ w, shown a w → M.eval w = outcome w) :
    run M.step M.root [] ≠ run M.step M.root [a] := by
  intro eq
  have loop : M.step M.root a = M.root := eq.symm
  have final := ok [a,a,a] (Or.inr (Or.inr rfl))
  have first := ok [] (Or.inl rfl)
  simp [Machine.eval,Machine.resp,loop,outcome] at final first
  exact Bool.false_ne_true (first.symm.trans final)

def sampleMachine (A : Type) : Machine A Bool (Fin 3) where
  root := 0
  step := fun i _ => if i = 0 then 1 else 2
  out := fun i => decide (i = 2)

theorem sample_realizable (a : A) :
    ∀ w, shown a w → (sampleMachine A).eval w = outcome w := by
  rintro w (rfl|rfl|rfl) <;> rfl

end Counterexample

section Five
/-- The input true represents a, false represents b. -/
def Five (M : Machine Bool Bool S) : Prop :=
  M.eval [] = false ∧ M.eval [true] = true ∧ M.eval [true,true] = false ∧
  M.eval [false] = false ∧ M.eval [true,false] = true

def parity : List Bool → Bool
  | [] => false
  | true :: w => !(parity w)
  | false :: w => parity w

def witness : Machine Bool Bool Bool where
  step := fun s a => if a then !s else s
  out := id
  root := false

theorem five_possible : Five witness := ⟨rfl,rfl,rfl,rfl,rfl⟩

variable [Fintype S] (M : Machine Bool Bool S)

theorem minimum_two (ok : Five M) : 2 ≤ Fintype.card S := by
  have inj := (Fintype.equivFin S).injective
  have neq : M.root ≠ M.step M.root true := by
    intro e
    have a : M.out M.root = false := ok.1
    have b : M.out (M.step M.root true) = true := ok.2.1
    rw [e] at a
    exact Bool.false_ne_true (a.symm.trans b)
  by_contra small
  apply neq
  apply inj
  apply Fin.ext
  have h := ((Fintype.equivFin S) M.root).isLt
  have k := ((Fintype.equivFin S) (M.step M.root true)).isLt
  omega

theorem five_transitions (ok : Five M) (size : Fintype.card S ≤ 2) :
    let p := M.root
    let q := M.step p true
    p ≠ q ∧ M.step q true = p ∧ M.step p false = p ∧ M.step q false = q := by
  intro p q
  have a : M.out p = false := ok.1
  have b : M.out q = true := ok.2.1
  have neq : p ≠ q := by
    intro e
    rw [e] at a
    exact Bool.false_ne_true (a.symm.trans b)
  have both (s : S) : s = p ∨ s = q := by
    let e := Fintype.equivFin S
    have h : (e p).val ≠ (e q).val := fun eq => neq (e.injective (Fin.ext eq))
    have hh : (e s).val = (e p).val ∨ (e s).val = (e q).val := by
      have hp := (e p).isLt
      have hq := (e q).isLt
      have hs := (e s).isLt
      omega
    exact hh.imp (fun v => e.injective (Fin.ext v)) (fun v => e.injective (Fin.ext v))
  have fp (s : S) (h : M.out s = false) : s = p := by
    rcases both s with h'|rfl
    · exact h'
    · exact False.elim (Bool.false_ne_true (h.symm.trans b))
  have tq (s : S) (h : M.out s = true) : s = q := by
    rcases both s with h'|h'
    · rw [h'] at h
      exact False.elim (Bool.false_ne_true (a.symm.trans h))
    · exact h'
  exact ⟨neq,fp _ ok.2.2.1,fp _ ok.2.2.2.1,tq _ ok.2.2.2.2⟩

theorem five_identify (ok : Five M) (size : Fintype.card S ≤ 2) :
    M.eval = parity := by
  obtain ⟨_,flip,stay,stay'⟩ := five_transitions M ok size
  have pair (w : List Bool) :
      M.resp M.root w = parity w ∧ M.resp (M.step M.root true) w = !(parity w) := by
    induction w with
    | nil => exact ⟨ok.1,ok.2.1⟩
    | cons a w ih =>
      cases a
      · simpa only [Machine.resp,run_cons,stay,stay',parity] using ih
      · simpa only [Machine.resp,run_cons,flip,parity,Bool.not_not] using And.intro ih.2 ih.1
  exact funext fun w => (pair w).1

end Five
end RC.Restricted
