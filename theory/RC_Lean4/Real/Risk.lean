import RC.Core
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Equation (4.10). We count labelled machines, even when different choices
have identical behavior. Probability is expressed through the finite event
laws used here. IID means the product formula for arbitrary rectangles.
No bound on the length of a word or on the support of its law is required.
-/
set_option autoImplicit false
noncomputable section
namespace RC.Risk

variable {m C K k n : ℕ} {S X Y H : Type}

abbrev History (m : ℕ) := List (Fin m)

/-- Root, deterministic transition table, and output labels. -/
abbrev Table (m C k : ℕ) :=
  Fin k × ((Fin k × Fin m) → Fin k) × (Fin k → Fin C)

/-- The index i represents i+1 states, so that the state count runs from 1 to K. -/
abbrev Model (m C K : ℕ) := Σ i : Fin K, Table m C (i.val + 1)

def machine (t : Table m C k) : Machine (Fin m) (Fin C) (Fin k) where
  root := t.1
  step := fun s a => t.2.1 (s, a)
  out := t.2.2

def predict (h : Model m C K) : History m → Fin C := (machine h.2).eval

def modelCount (m C K : ℕ) : ℕ :=
  ∑ i : Fin K, (i.val+1)^((i.val+1)*m+1) * C^(i.val+1)

theorem table_card (m C k : ℕ) :
    Fintype.card (Table m C k) = k^(k*m+1) * C^k := by
  simp only [Table, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ]
  ring

theorem model_card (m C K : ℕ) :
    Fintype.card (Model m C K) = modelCount m C K := by
  unfold Model modelCount
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun _ _ => table_card _ _ _)

theorem modelCount_pos (m : ℕ) (hC : 0 < C) (hK : 0 < K) :
    0 < modelCount m C K := by
  rw [← model_card, Fintype.card_pos_iff]
  exact ⟨⟨⟨0, hK⟩, ⟨0, by simp⟩, (fun p => p.1), fun _ => ⟨0, hC⟩⟩⟩

/-- Renumbering states does not affect behavior. -/
def encode (M : Machine (Fin m) (Fin C) S) (e : S ≃ Fin k) : Table m C k :=
  (e M.root, (fun p => e (M.step (e.symm p.1) p.2)), fun i => M.out (e.symm i))

theorem encode_eval (M : Machine (Fin m) (Fin C) S) (e : S ≃ Fin k) :
    (machine (encode M e)).eval = M.eval := by
  have hr (s : S) (w : History m) :
      (machine (encode M e)).resp (e s) w = M.resp s w := by
    induction w generalizing s with
    | nil =>
      change M.out (e.symm (e s)) = M.out s
      rw [e.symm_apply_apply]
    | cons a w ih =>
      change (machine (encode M e)).resp (e (M.step (e.symm (e s)) a)) w =
        M.resp (M.step s a) w
      rw [e.symm_apply_apply, ih]
  exact funext (hr M.root)

theorem numbered [Fintype S] (M : Machine (Fin m) (Fin C) S) (hk : Fintype.card S ≤ K) :
    ∃ h : Model m C K, predict h = M.eval := by
  have hp : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨M.root⟩
  let i : Fin K := ⟨Fintype.card S - 1, by omega⟩
  have he : Fintype.card S = i.val + 1 := by
    change Fintype.card S = Fintype.card S - 1 + 1
    omega
  let e := (Fintype.equivFin S).trans (finCongr he)
  exact ⟨⟨i, encode M e⟩, encode_eval M e⟩

/-- A separating observation exists for every behaviorally incorrect model. -/
def Separates (p : H → X → Y) (F : X → Y) (legal seen : Set X) : Prop :=
  ∀ h, (∃ x ∈ legal, p h x ≠ F x) → ∃ x ∈ seen, p h x ≠ F x

theorem identified {p : H → X → Y} {F : X → Y} {legal seen : Set X}
    (sep : Separates p F legal seen) (h : H) (fit : ∀ x ∈ seen, p h x = F x) :
    ∀ x ∈ legal, p h x = F x := by
  intro x hx
  by_contra hn
  obtain ⟨z, hz, hne⟩ := sep h ⟨x, hx, hn⟩
  exact hne (fit z hz)

/-- The bound on the size of a minimum consistent machine is derived from
realizability and minimality, not assumed for the learned machine. -/
theorem identify_minimal [Fintype S] (F : History m → Fin C)
    (legal seen : Set (History m)) (obs : seen ⊆ legal)
    (truth : ∃ h : Model m C K, ∀ x ∈ legal, predict h x = F x)
    (sep : Separates (predict (m := m) (C := C) (K := K)) F legal seen)
    (M : Machine (Fin m) (Fin C) S) (fit : ∀ x ∈ seen, M.eval x = F x)
    (minimal : ∀ j, ∀ t : Table m C j, (∀ x ∈ seen, (machine t).eval x = F x) →
       Fintype.card S ≤ j) :
    Fintype.card S ≤ K ∧ ∀ x ∈ legal, M.eval x = F x := by
  obtain ⟨trueModel, ht⟩ := truth
  have hk : Fintype.card S ≤ K :=
    (minimal _ trueModel.2 (fun x hx => ht x (obs hx))).trans trueModel.1.isLt
  obtain ⟨h, hh⟩ := numbered M hk
  refine ⟨hk, ?_⟩
  rw [← hh] at fit ⊢
  exact identified sep h fit

/-- A normalized nonnegative law, with additivity only required for
disjoint events. All of the events used below are subsets of a discrete space. -/
structure Law (X : Type) where
  mass : Set X → ℝ
  nonneg : ∀ s, 0 ≤ mass s
  total : mass Set.univ = 1
  add : ∀ s t, Disjoint s t → mass (s ∪ t) = mass s + mass t

theorem Law.empty (P : Law X) : P.mass ∅ = 0 := by
  have h := P.add ∅ ∅ (by simp)
  simp only [Set.union_self] at h
  linarith

theorem Law.compl (P : Law X) (s : Set X) : P.mass sᶜ = 1 - P.mass s := by
  have h := P.add s sᶜ (Set.disjoint_left.mpr (fun _ h₁ h₂ => h₂ h₁))
  rw [Set.union_compl_self, P.total] at h
  linarith

theorem Law.mono (P : Law X) {s t : Set X} (h : s ⊆ t) : P.mass s ≤ P.mass t := by
  have he := P.add s (t \ s) Set.disjoint_sdiff_right
  rw [Set.union_diff_cancel h] at he
  exact he.symm ▸ le_add_of_nonneg_right (P.nonneg (t \ s))

theorem Law.union_le (P : Law X) (s t : Set X) :
    P.mass (s ∪ t) ≤ P.mass s + P.mass t := by
  have h := P.add s (t \ s) Set.disjoint_sdiff_right
  rw [Set.union_diff_self] at h
  exact h.trans_le (add_le_add le_rfl (P.mono Set.diff_subset))

/-- Finite union bound, proved directly from disjoint additivity. -/
theorem Law.union_bound (P : Law X) (E : H → Set X) (s : Finset H) :
    P.mass {x | ∃ i ∈ s, x ∈ E i} ≤ ∑ i ∈ s, P.mass (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P.empty]
  | @insert i s hi ih =>
    have he : {x | ∃ j ∈ insert i s, x ∈ E j} = E i ∪ {x | ∃ j ∈ s, x ∈ E j} := by
      ext x
      simp
    rw [he, Finset.sum_insert hi]
    exact (P.union_le _ _).trans (add_le_add le_rfl ih)

def IID (D : Law X) (P : Law (Fin n → X)) : Prop :=
  ∀ E : Fin n → Set X, P.mass {sample | ∀ i, sample i ∈ E i} = ∏ i, D.mass (E i)

def risk (D : Law X) (F g : X → Y) : ℝ := D.mass {x | g x ≠ F x}

def Fits (F g : X → Y) (sample : Fin n → X) : Prop :=
  ∀ i, g (sample i) = F (sample i)

theorem correct_mass (D : Law X) (F g : X → Y) :
    D.mass {x | g x = F x} = 1 - risk D F g := by
  have h : {x | g x ≠ F x} = {x | g x = F x}ᶜ := rfl
  rw [risk, h, D.compl]
  ring

theorem fit_probability {D : Law X} {P : Law (Fin n → X)} (iid : IID D P)
    (F g : X → Y) : P.mass {s | Fits F g s} = (1 - risk D F g)^n := by
  have h := iid (fun _ => {x | g x = F x})
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, correct_mass] at h
  exact h

theorem one_model {D : Law X} {P : Law (Fin n → X)} (iid : IID D P)
    (F g : X → Y) (ε : ℝ) :
    P.mass {s | Fits F g s ∧ ε < risk D F g} ≤ Real.exp ((n : ℝ) * (-ε)) := by
  by_cases hr : ε < risk D F g
  · have ha : 0 ≤ 1 - risk D F g := (correct_mass D F g) ▸ D.nonneg _
    have hub : 1 - risk D F g ≤ Real.exp (-ε) :=
      le_trans (by linarith : 1 - risk D F g ≤ -ε + 1) (Real.add_one_le_exp _)
    simp only [hr, and_true]
    rw [fit_probability iid, Real.exp_nat_mul]
    exact pow_le_pow_left₀ ha hub n
  · simp only [hr, and_false, Set.setOf_false, P.empty]
    exact (Real.exp_pos _).le

def BadSample (p : H → X → Y) (D : Law X) (F : X → Y) (ε : ℝ) (s : Fin n → X) : Prop :=
  ∃ h, Fits F (p h) s ∧ ε < risk D F (p h)

theorem finite_risk [Fintype H] {D : Law X} {P : Law (Fin n → X)}
    (iid : IID D P) (p : H → X → Y) (F : X → Y) (ε : ℝ) :
    P.mass {s | BadSample p D F ε s} ≤
      (Fintype.card H : ℝ) * Real.exp ((n : ℝ) * (-ε)) := by
  let E (h : H) := {s : Fin n → X | Fits F (p h) s ∧ ε < risk D F (p h)}
  have hu := P.union_bound E Finset.univ
  simp only [Finset.mem_univ, true_and] at hu
  have hb := Finset.sum_le_card_nsmul Finset.univ (fun h => P.mass (E h))
    (Real.exp ((n : ℝ) * (-ε))) (fun h _ => one_model iid F (p h) ε)
  rw [Finset.card_univ, nsmul_eq_mul] at hb
  exact hu.trans hb

/-- The natural logarithmic sample threshold implies the desired exponential
tail inequality. Only positivity of δ and ε is needed. -/
theorem log_sample_bound {M : ℕ} {ε δ : ℝ}
    (hM : 0 < M) (hε : 0 < ε) (hδ : 0 < δ)
    (hn : (Real.log M + Real.log (1 / δ)) / ε ≤ (n : ℝ)) :
    (M : ℝ) * Real.exp ((n : ℝ) * (-ε)) ≤ δ := by
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have h := (div_le_iff₀ hε).mp hn
  rw [one_div, Real.log_inv] at h
  calc
    _ = Real.exp (Real.log M + (n : ℝ) * (-ε)) := by rw [Real.exp_add, Real.exp_log hm]
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := Real.exp_log hδ

/-- Generic samples can be, in particular, the subtype of legal histories.
The map word sends a sample to its actual input word. -/
theorem model_risk_on {D : Law X} {P : Law (Fin n → X)} (iid : IID D P)
    (word : X → History m) (F : X → Fin C) {ε δ : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hε : 0 < ε) (hδ : 0 < δ)
    (hn : (Real.log (modelCount m C K) + Real.log (1 / δ)) / ε ≤ (n : ℝ)) :
    P.mass {s | BadSample (fun h : Model m C K => predict h ∘ word) D F ε s} ≤ δ := by
  have hu := finite_risk iid (fun h : Model m C K => predict h ∘ word) F ε
  rw [model_card] at hu
  exact hu.trans (log_sample_bound (modelCount_pos m hC hK) hε hδ hn)

/-- Equation (4.10), simultaneously over every consistent model. Nothing
requires that a particular fitted model be selected before seeing the data. -/
theorem equation_4_10 {D : Law (History m)} {P : Law (Fin n → History m)}
    (iid : IID D P) (F : History m → Fin C) {ε δ : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hε : 0 < ε) (hδ : 0 < δ)
    (hn : (Real.log (modelCount m C K) + Real.log (1 / δ)) / ε ≤ (n : ℝ)) :
    P.mass {s | ∃ h : Model m C K, Fits F (predict h) s ∧ ε < risk D F (predict h)} ≤ δ :=
  model_risk_on iid id F hC hK hε hδ hn

/-- A learner can even choose the type of its finite state set from the sample.
Whenever the learner always returns a consistent machine subject to the capacity
bound, the probability of excessive risk for its chosen machine is at most δ. -/
theorem selected_risk {D : Law (History m)} {P : Law (Fin n → History m)}
    (iid : IID D P) (F : History m → Fin C) {ε δ : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hε : 0 < ε) (hδ : 0 < δ)
    (hn : (Real.log (modelCount m C K) + Real.log (1 / δ)) / ε ≤ (n : ℝ))
    (states : (Fin n → History m) → Type) [∀ s, Fintype (states s)]
    (learn : ∀ s, Machine (Fin m) (Fin C) (states s))
    (size : ∀ s, Fintype.card (states s) ≤ K)
    (fit : ∀ s, Fits F (learn s).eval s) :
    P.mass {s | ε < risk D F (learn s).eval} ≤ δ := by
  refine (P.mono ?_).trans (equation_4_10 iid F hC hK hε hδ hn)
  intro s hs
  obtain ⟨h, he⟩ := numbered (learn s) (size s)
  exact ⟨h, he.symm ▸ fit s, he.symm ▸ (show ε < risk D F (learn s).eval from hs)⟩

/-! For finite support the two laws and their independence can be constructed
from the atom weights alone. The ambient space X can still be infinite, and
different atoms can encode the same word. -/
section FiniteSupport
variable {I : Type} [Fintype I]

structure Weights (I : Type) [Fintype I] where
  val : I → ℝ
  nonneg : ∀ i, 0 ≤ val i
  total : ∑ i, val i = 1

def Weights.law (w : Weights I) (f : I → X) : Law X := by
  classical
  refine {
    mass := fun S => ∑ i, if f i ∈ S then w.val i else 0
    nonneg := ?_
    total := ?_
    add := ?_ }
  · intro S
    apply Finset.sum_nonneg
    intro i _
    split
    · exact w.nonneg i
    · exact le_rfl
  · simpa using w.total
  · intro S T hd
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hs : f i ∈ S
    · have ht := Set.disjoint_left.mp hd hs
      simp [hs, ht]
    · simp [hs]

def Weights.product (w : Weights I) (n : ℕ) : Weights (Fin n → I) where
  val := fun v => ∏ i, w.val (v i)
  nonneg := fun v => Finset.prod_nonneg (fun i _ => w.nonneg (v i))
  total := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => I) (fun _ j => w.val j)]
    simp [w.total]

def Weights.samples (w : Weights I) (f : I → X) (n : ℕ) : Law (Fin n → X) :=
  (w.product n).law (fun v i => f (v i))

theorem Weights.iid (w : Weights I) (f : I → X) (n : ℕ) :
    IID (w.law f) (w.samples f n) := by
  classical
  intro E
  let event := {s : Fin n → X | ∀ i, s i ∈ E i}
  simp only [Weights.samples, Weights.law, Weights.product]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : (fun i => f (v i)) ∈ event
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro i _
    exact (if_pos (h i)).symm
  · rw [if_neg h]
    change ¬ ∀ i, f (v i) ∈ E i at h
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

/-- A concrete finite-support version without any IID hypothesis supplied
by the caller. All samples are generated by the product weights. -/
theorem finite_support_risk (w : Weights I) (f : I → History m)
    (F : History m → Fin C) {ε δ : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hε : 0 < ε) (hδ : 0 < δ)
    (hn : (Real.log (modelCount m C K) + Real.log (1 / δ)) / ε ≤ (n : ℝ)) :
    (w.samples f n).mass {s | ∃ h : Model m C K,
       Fits F (predict h) s ∧ ε < risk (w.law f) F (predict h)} ≤ δ :=
  equation_4_10 (w.iid f n) F hC hK hε hδ hn

end FiniteSupport
end RC.Risk
