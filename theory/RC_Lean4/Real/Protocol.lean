import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Deterministic protocol and trajectory elimination. X may contain the entire
readout window and protocol state. A stop symbol is an ordinary member of C,
whereas none means silence. -/
set_option autoImplicit false
noncomputable section
namespace RC.Protocol
variable {X A C P : Type}

/-- Valid ties may be resolved by any deterministic choice. -/
def Valid (q ρ s : C → ℝ) : Option C → Prop
  | none => ∀ c, ρ c < q c
  | some y => q y ≤ ρ y ∧ ∀ c, q c ≤ ρ c → s c ≤ s y

def Strict (q ρ s : C → ℝ) : Option C → Prop
  | none => ∀ c, ρ c < q c
  | some y => q y ≤ ρ y ∧ ∀ c, c ≠ y → q c ≤ ρ c → s c < s y

theorem strict_decodes {q ρ s : C → ℝ} {actual desired : Option C}
    (hv : Valid q ρ s actual) (hw : Strict q ρ s desired) : actual = desired := by
  cases actual with
  | none =>
    cases desired with
    | none => rfl
    | some y => exact False.elim ((not_lt_of_ge hw.1) (hv y))
  | some z =>
    cases desired with
    | none => exact False.elim ((not_lt_of_ge hv.1) (hw z))
    | some y =>
      by_cases e : z = y
      · exact congrArg some e
      exact False.elim ((not_lt_of_ge (hv.2 y hw.1)) (hw.2 z e hv.1))

theorem positive_margin {q ρ s : C → ℝ} {γq γs : ℝ} {y : C}
    (hq : 0 < γq) (hs : 0 < γs) (pass : q y ≤ ρ y - γq)
    (lead : ∀ c, c ≠ y → γs ≤ s y - s c) :
    Strict q ρ s (some y) := by
  refine ⟨by linarith, fun c ne _ => ?_⟩
  linarith [lead c ne]

def follow (step : ℕ → X → A → X) (input : ℕ → X → A) (start : X) : ℕ → X
  | 0 => start
  | t+1 => step t (follow step input start t) (input t (follow step input start t))

/-- The candidate branch controls every readout used by feedback, not merely the last. -/
theorem feedback_branch (step : ℕ → X → A → X)
    (read : ℕ → X → Option C) (feed : ℕ → X → Option C → A)
    (q ρ s : ℕ → X → C → ℝ) (H : ℕ → X) (label : ℕ → Option C)
    (start : X) (T : ℕ) (initial : H 0 = start)
    (law : ∀ t x, Valid (q t x) (ρ t x) (s t x) (read t x))
    (margin : ∀ t, t ≤ T → Strict (q t (H t)) (ρ t (H t)) (s t (H t)) (label t))
    (path : ∀ t, t < T → H (t+1) = step t (H t) (feed t (H t) (label t))) :
    let actual := follow step (fun t x => feed t x (read t x)) start
    ∀ t, t ≤ T → actual t = H t ∧ read t (actual t) = label t ∧
      feed t (actual t) (read t (actual t)) = feed t (H t) (label t) := by
  intro actual t ht
  have rec : ∀ j, j ≤ T → actual j = H j := by
    intro j hj
    induction j with
    | zero => exact initial.symm
    | succ j ih =>
      have h := ih (Nat.le_of_succ_le hj)
      have o := strict_decodes (law j (H j)) (margin j (Nat.le_of_succ_le hj))
      change step j (actual j) (feed j (actual j) (read j (actual j))) = _
      rw [h,o,path j hj]
  have h := rec t ht
  rw [h,strict_decodes (law t (H t)) (margin t ht)]
  exact ⟨rfl,rfl,rfl⟩

def rollout (step : P → ℕ → X → X) (start : P → X) (p : P) : ℕ → X
  | 0 => start p
  | n+1 => step p n (rollout step start p n)

def window (T : ℕ) (h : ℕ → X) (t : Fin (T+1)) := h t.val

/-- Equation (2.4). P may package structure and parameters. Equality of attainable
cost sets also preserves an attained minimum, without presupposing attainment. -/
theorem eliminate_trajectory (step : P → ℕ → X → X) (start : P → X) (T : ℕ)
    (legal : P → Prop) (ok : P → (Fin (T+1) → X) → Prop)
    (cost : P → (Fin (T+1) → X) → ℝ) :
    {v | ∃ p h, legal p ∧ h 0 = start p ∧ (∀ t, t < T → h (t+1) = step p t (h t)) ∧
      ok p (window T h) ∧ cost p (window T h) = v} =
    {v | ∃ p, legal p ∧ ok p (window T (rollout step start p)) ∧
      cost p (window T (rollout step start p)) = v} := by
  ext v
  constructor
  · rintro ⟨p,h,hl,h₀,ht,hg,hv⟩
    have equal : ∀ t, t ≤ T → h t = rollout step start p t := by
      intro t bound
      induction t with
      | zero => exact h₀
      | succ t ih => rw [ht t bound,rollout,ih (Nat.le_of_succ_le bound)]
    have same : window T h = window T (rollout step start p) := by
      funext t
      exact equal _ (Nat.le_of_lt_succ t.isLt)
    rw [same] at hg hv
    exact ⟨p,hl,hg,hv⟩
  · rintro ⟨p,hl,hg,hv⟩
    exact ⟨p,rollout step start p,hl,rfl,fun _ _ => rfl,hg,hv⟩

/-- Dependence along a time-unrolled graph. -/
def reaches (edge : ℕ → C → C → Prop) (src : C → Prop) : ℕ → C → Prop
  | 0 => src
  | t+1 => fun i => ∃ j, edge t j i ∧ reaches edge src t j

theorem propagation (edge : ℕ → C → C → Prop) (f : ℕ → (C → X) → C → X)
    (locality : ∀ t h k i, (∀ j, edge t j i → h j = k j) → f t h i = f t k i)
    (H G : ℕ → C → X) (a : ∀ t, H (t+1) = f t (H t)) (b : ∀ t, G (t+1) = f t (G t))
    (t : ℕ) (i : C) (diff : H t i ≠ G t i) :
    reaches edge (fun j => H 0 j ≠ G 0 j) t i := by
  classical
  induction t generalizing i with
  | zero => exact diff
  | succ t ih =>
    by_contra h
    apply diff
    rw [a,b]
    apply locality
    intro j e
    by_contra d
    exact h ⟨j,e,ih j d⟩

end RC.Protocol
