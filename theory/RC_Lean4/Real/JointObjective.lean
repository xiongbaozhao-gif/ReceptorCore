import Mathlib.Data.Real.Basic

/-! Equation (2.4) with arbitrary experience index R. A candidate p may
    bundle a discrete structure, its continuous parameters and its chosen
    protocol. X p is allowed to change with the structure. The step acts on
    the complete state, which may include feedback and readout memory.
    Constraints and costs may depend jointly on all experience windows. -/
set_option autoImplicit false
noncomputable section
namespace RC.JointObjective
variable {P R V : Type} {X : P → Type}

abbrev Windows (T : R → ℕ) (Z : Type) := (r : R) → Fin (T r + 1) → Z

structure Problem (P R : Type) (X : P → Type) (V : Type) where
  horizon : P → R → ℕ
  entry : (p : P) → R → X p
  step : (p : P) → R → ℕ → X p → X p
  legal : P → Prop
  satisfy : (p : P) → Windows (horizon p) (X p) → Prop
  cost : (p : P) → Windows (horizon p) (X p) → V

variable (Q : Problem P R X V)

def run (p : P) (r : R) : ℕ → X p
  | 0 => Q.entry p r
  | t+1 => Q.step p r t (run p r t)

def observe (p : P) (h : R → ℕ → X p) : Windows (Q.horizon p) (X p) :=
  fun r t => h r t.val

def Follows (p : P) (h : R → ℕ → X p) : Prop :=
  (∀ r, h r 0 = Q.entry p r) ∧
  ∀ r t, t < Q.horizon p r → h r (t+1) = Q.step p r t (h r t)

def Explicit (p : P) (h : R → ℕ → X p) : Prop :=
  Q.legal p ∧ Follows Q p h ∧ Q.satisfy p (observe Q p h)

def Reduced (p : P) : Prop :=
  Q.legal p ∧ Q.satisfy p (observe Q p (run Q p))

theorem run_follows (p : P) : Follows Q p (run Q p) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

/-- Equality is required only through each declared horizon. -/
theorem window_unique (p : P) (h : R → ℕ → X p) (hh : Follows Q p h) :
    observe Q p h = observe Q p (run Q p) := by
  have eq (r : R) (t : ℕ) (ht : t ≤ Q.horizon p r) : h r t = run Q p r t := by
    induction t with
    | zero => exact hh.1 r
    | succ t ih => rw [hh.2 r t ht, run, ih (Nat.le_of_succ_le ht)]
  funext r t
  exact eq r t.val (Nat.le_of_lt_succ t.isLt)

theorem explicit_iff (p : P) (h : R → ℕ → X p) :
    Explicit Q p h ↔ Follows Q p h ∧ Reduced Q p := by
  constructor
  · rintro ⟨hl,hf,hs⟩
    rw [window_unique Q p h hf] at hs
    exact ⟨hf,hl,hs⟩
  · rintro ⟨hf,hl,hs⟩
    exact ⟨hl,hf,by rw [window_unique Q p h hf]; exact hs⟩

theorem fixed_candidate_iff (p : P) (v : V) :
    (∃ h, Explicit Q p h ∧ Q.cost p (observe Q p h) = v) ↔
    Reduced Q p ∧ Q.cost p (observe Q p (run Q p)) = v := by
  constructor
  · rintro ⟨h,hf,he⟩
    rw [window_unique Q p h hf.2.1] at he
    exact ⟨((explicit_iff Q p h).mp hf).2,he⟩
  · rintro ⟨hr,he⟩
    exact ⟨run Q p,(explicit_iff Q _ _).mpr ⟨run_follows Q p,hr⟩,he⟩

def explicitCosts : Set V :=
  {v | ∃ p h, Explicit Q p h ∧ Q.cost p (observe Q p h) = v}

def reducedCosts : Set V :=
  {v | ∃ p, Reduced Q p ∧ Q.cost p (observe Q p (run Q p)) = v}

/-- Equality of attainable values, including the infeasible case. -/
theorem joint_costs_eq : explicitCosts Q = reducedCosts Q := by
  ext v
  exact exists_congr (fun p => fixed_candidate_iff Q p v)

section Minima
variable [Preorder V]

def ExplicitOptimum (p : P) (h : R → ℕ → X p) : Prop :=
  Explicit Q p h ∧ IsLeast (explicitCosts Q) (Q.cost p (observe Q p h))

def ReducedOptimum (p : P) : Prop :=
  Reduced Q p ∧ IsLeast (reducedCosts Q) (Q.cost p (observe Q p (run Q p)))

theorem optimum_iff (p : P) (h : R → ℕ → X p) :
    ExplicitOptimum Q p h ↔ Follows Q p h ∧ ReducedOptimum Q p := by
  rw [ExplicitOptimum,explicit_iff,joint_costs_eq]
  constructor
  · rintro ⟨⟨hf,hr⟩,hl⟩
    rw [window_unique Q p h hf] at hl
    exact ⟨hf,hr,hl⟩
  · rintro ⟨hf,hr,hl⟩
    rw [window_unique Q p h hf]
    exact ⟨⟨hf,hr⟩,hl⟩

/-- Elimination preserves exactly the optimal candidate set. Neither side
    has to possess an optimizer. -/
theorem minimizers_eq :
    {p | ∃ h, ExplicitOptimum Q p h} = {p | ReducedOptimum Q p} := by
  ext p
  constructor
  · rintro ⟨h,hh⟩
    exact ((optimum_iff Q p h).mp hh).2
  · intro ho
    exact ⟨run Q p,(optimum_iff Q _ _).mpr ⟨run_follows Q p,ho⟩⟩

end Minima

/-- The three-term objective in (2.4). The shared term can compare states
    from different experiences and different times. -/
theorem equation_2_4 (T : P → R → ℕ) (entry : (p : P) → R → X p)
    (step : (p : P) → R → ℕ → X p → X p) (legal : P → Prop)
    (satisfy : (p : P) → Windows (T p) (X p) → Prop)
    (edit parameter : P → ℝ) (shared : (p : P) → Windows (T p) (X p) → ℝ)
    (lam beta : ℝ) :
    let objective := fun p h => edit p + lam * parameter p + beta * shared p h
    let M : Problem P R X ℝ := ⟨T,entry,step,legal,satisfy,objective⟩
    explicitCosts M = reducedCosts M ∧
      {p | ∃ h, ExplicitOptimum M p h} = {p | ReducedOptimum M p} := by
  intro _ M
  exact ⟨joint_costs_eq M,minimizers_eq M⟩

end RC.JointObjective
end
