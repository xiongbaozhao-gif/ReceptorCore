import BatchPhysical

/-! Capacity counting, old evidence, and fresh independent samples.
The pool is fixed before the sample quantified by the probability bound.
No claim about a lower bound on the number of labels actually necessary. -/
set_option autoImplicit false
noncomputable section
namespace RC.Prior
open RC.Risk RC.BatchPhysical RC.SampleLink

variable {m C K k n : ℕ}

theorem count_bound (m : ℕ) (hC : 0 < C) (hK : 0 < K) :
    modelCount m C K ≤ K ^ (K*m+2) * C^K := by
  have b (i : Fin K) (_ : i ∈ (Finset.univ : Finset (Fin K))) :
      (i.val+1)^((i.val+1)*m+1) * C^(i.val+1) ≤ K^(K*m+1) * C^K := by
    have h : i.val+1 ≤ K := i.isLt
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left h _).trans
        (Nat.pow_le_pow_right hK (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) 1)))
      (Nat.pow_le_pow_right hC h)
  have hu := Finset.sum_le_card_nsmul Finset.univ
    (fun i : Fin K => (i.val+1)^((i.val+1)*m+1) * C^(i.val+1))
    (K^(K*m+1) * C^K) b
  rw [Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hu
  unfold modelCount
  refine hu.trans_eq ?_
  rw [show K*m+2 = K*m+1+1 from rfl,pow_succ]
  ring

theorem log_capacity (m : ℕ) (hC : 0 < C) (hK : 0 < K) :
    Real.log (modelCount m C K) ≤
      ((K : ℝ)*m + 2) * Real.log K + (K : ℝ) * Real.log C := by
  have kc : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have cc : 0 < (C : ℝ) := Nat.cast_pos.mpr hC
  have hl := Real.log_le_log (Nat.cast_pos.mpr (modelCount_pos m hC hK))
    (Nat.cast_le.mpr (count_bound m hC hK))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Real.log_mul (pow_pos kc _).ne' (pow_pos cc _).ne',
    Real.log_pow,Real.log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hl
  exact hl

/-- The same risk bound applies to all k+1 bipolar networks compiled
from consistent capacity-bounded tables, not only a particular minimum. -/
theorem theorem_4_13 {D : Law (History m)} {P : Law (Fin n → History m)}
    (iid : IID D P) (F : History m → Fin C) {ε δ : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hε : 0 < ε) (hδ : 0 < δ)
    (hn : (Real.log (modelCount m C K) + Real.log (1 / δ)) / ε ≤ (n : ℝ))
    (v κ : ℝ) (hv : 0 < v) :
    P.mass {s | ∃ k ≤ K, ∃ t : Table m C k,
                  Fits (some ∘ F) (prediction t v κ) s ∧
                  ε < risk D (some ∘ F) (prediction t v κ)} ≤ δ := by
  refine (P.mono ?_).trans (equation_4_10 iid F hC hK hε hδ hn)
  rintro s ⟨j,hj,t,fit,bad⟩
  obtain ⟨h,e⟩ := numbered (K := K) (machine t) (by simpa using hj)
  refine ⟨h,?_,?_⟩
  · rw [e]
    rw [prediction_eq t v κ hv] at fit
    exact fun i => Option.some.inj (fit i)
  · rw [e]
    rwa [prediction_risk _ _ _ _ _ hv] at bad

def budget (M : ℕ) (ε δ : ℝ) : ℝ :=
  (Real.log M + Real.log (1 / δ)) / ε

theorem saved_budget {M₀ M₁ : ℕ} (hm : M₁ ≤ M₀) (h : 0 < M₁)
    {ε : ℝ} (he : 0 < ε) (δ : ℝ) :
    budget M₁ ε δ ≤ budget M₀ ε δ ∧
    budget M₀ ε δ - budget M₁ ε δ = Real.log ((M₀ : ℝ) / M₁) / ε := by
  have hp : 0 < (M₁ : ℝ) := Nat.cast_pos.mpr h
  have le : (M₁ : ℝ) ≤ M₀ := Nat.cast_le.mpr hm
  unfold budget
  refine ⟨div_le_div_of_nonneg_right (add_le_add_right (Real.log_le_log hp le) _) he.le,?_⟩
  rw [Real.log_div (hp.trans_le le).ne' hp.ne',← sub_div]
  ring

section Prior
variable {X Y H : Type} {D : Law X} {P : Law (Fin n → X)}

theorem pool_risk (iid : IID D P) (p : H → X → Y) (F : X → Y) (S : Finset H)
    (nonempty : S.Nonempty) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (hn : budget S.card ε δ ≤ (n : ℝ)) :
    P.mass {s | ∃ h ∈ S, Fits F (p h) s ∧ ε < risk D F (p h)} ≤ δ := by
  let E (h : H) := {s : Fin n → X | Fits F (p h) s ∧ ε < risk D F (p h)}
  have hu := P.union_bound E S
  have hb := Finset.sum_le_card_nsmul S (fun h => P.mass (E h))
    (Real.exp ((n : ℝ) * (-ε))) (fun h _ => one_model iid F (p h) ε)
  rw [nsmul_eq_mul] at hb
  exact (hu.trans hb).trans (log_sample_bound (Finset.card_pos.mpr nonempty) he hd hn)

/-- Every old word imposes its own observed label. The reduction of the
sufficient real-valued threshold is stated before rounding to an integer. -/
theorem old_evidence (iid : IID D P) (p : H → X → Y) (F : X → Y)
    (S₀ : Finset H) (W : Finset X) (truth : ∃ h ∈ S₀, p h = F)
    [DecidablePred (fun h => ∀ x ∈ W, p h x = F x)]
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    let S₁ := S₀.filter (fun h => ∀ x ∈ W, p h x = F x)
    S₁.Nonempty ∧ S₁.card ≤ S₀.card ∧
    budget S₁.card ε δ ≤ budget S₀.card ε δ ∧
    budget S₀.card ε δ - budget S₁.card ε δ =
      Real.log ((S₀.card : ℝ) / S₁.card) / ε ∧
    (budget S₁.card ε δ ≤ (n : ℝ) →
      P.mass {s | ∃ h ∈ S₀, (∀ x ∈ W, p h x = F x) ∧
          Fits F (p h) s ∧ ε < risk D F (p h)} ≤ δ) := by
  intro S₁
  obtain ⟨t,ht,eq⟩ := truth
  have ne : S₁.Nonempty := ⟨t,Finset.mem_filter.mpr ⟨ht,fun x _ => congrFun eq x⟩⟩
  have le : S₁.card ≤ S₀.card := Finset.card_le_card (Finset.filter_subset _ _)
  obtain ⟨mono,diff⟩ := saved_budget le (Finset.card_pos.mpr ne) he δ
  refine ⟨ne,le,mono,diff,?_⟩
  intro hn
  refine (P.mono ?_).trans (pool_risk iid p F S₁ ne he hd hn)
  rintro s ⟨h,hs,prior,fit,bad⟩
  exact ⟨h,Finset.mem_filter.mpr ⟨hs,prior⟩,fit,bad⟩

end Prior

/-- More consistent observations can only increase the minimum state count.
Here the two batches have arbitrary order and need not be prefix closed. -/
theorem capacity_monotone {j : ℕ} {D E : Finset (History m)} {F : History m → Fin C}
    (sub : D ⊆ E) {s : Table m C j} {t : Table m C k}
    (a : Least F D s) (b : Least F E t) (truth : ∃ h : Model m C K, predict h = F) :
    j ≤ k ∧ k ≤ K := by
  obtain ⟨h,e⟩ := truth
  exact ⟨a.2 k t (fun w hw => b.1 w (sub hw)),
    (b.2 _ h.2 (fun w _ => congrFun e w)).trans h.1.isLt⟩

end RC.Prior
