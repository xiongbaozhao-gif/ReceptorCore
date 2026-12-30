import FiniteDomain
import Observation

/-! The final-draft bipolar implementation, including the endpoints of the
noise ball, covariance v I, omitted silent groups and unordered training. -/
set_option autoImplicit false
noncomputable section
namespace RC.BatchPhysical
open RC.RealGaussian RC.EndToEnd RC.Risk RC.SampleLink RC.Batch

section Compiler
variable {A S Y : Type} [DecidableEq S]

/-- Equality at a clipping threshold is safe for this bipolar code. -/
theorem boundary_step (L : List S) (nd : L.Nodup) (δ : S → A → S)
    (s : S) (hs : s ∈ L) (p : A × RVec S) (bound : ∀ i, |p.2 i| ≤ 1) :
    noisy L δ (realVec (Physical.phi s)) p = realVec (Physical.phi (δ s p.1)) := by
  funext i
  have ⟨lo, hi⟩ := abs_le.mp (bound i)
  unfold noisy clipR
  rw [drive_exact L nd δ s hs]
  rcases Physical.bipolar (δ s p.1) i with pos | neg
  · simp only [realVec, pos, Int.cast_one]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  · simp only [realVec, neg, Int.cast_neg, Int.cast_one]
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]

variable [Fintype S] [DecidableEq A] [Fintype A]

theorem boundary_run (L : List S) (nd : L.Nodup) (all : ∀ s, s ∈ L)
    (δ : S → A → S) (s : S) (w : List (A × RVec S))
    (bound : ∀ p ∈ w, ∀ i, |p.2 i| ≤ 1) :
    run (Bridge.perturbed L δ) (realVec (Physical.phi s)) w =
      realVec (Physical.phi (run δ s (w.map Prod.fst))) := by
  rw [Bridge.perturbed_eq L nd all]
  induction w generalizing s with
  | nil => rfl
  | cons p tail ih =>
    rw [run_cons,boundary_step L nd δ s (all s) p (bound p (List.Mem.head _)),
      List.map_cons,run_cons]
    exact ih _ (fun q hq => bound q (List.Mem.tail _ hq))

variable [DecidableEq Y] [Fintype Y]

/-- v is the scalar multiplying the identity in the covariance matrix. -/
def qv (L : List S) (o : S → Y) (v : ℝ) (h : RVec S) (y : Y) : ℝ :=
  distSq L h (center L (Physical.readout L o y)) / v

def rho (L : List S) (v : ℝ) : ℝ := ((L.length : ℝ) + 2) / v

def gap (L : List S) (o : S → Y) (v : ℝ) (y : Y) : ℝ :=
  2 / (v * radius L (Physical.readout L o y))

omit [DecidableEq S] [Fintype S] [Fintype Y] in
theorem covariance (L : List S) (o : S → Y) (v : ℝ) (hv : 0 < v) (h : RVec S) :
    qv L o v h = quadratic L o (Real.sqrt v) h ∧
    rho L v = threshold L (Real.sqrt v) ∧
    gap L o v = offset L o (Real.sqrt v) := by
  refine ⟨?_,?_,?_⟩
  · funext y
    rw [qv,quadratic,Real.sq_sqrt hv.le]
  · rw [rho,threshold,Real.sq_sqrt hv.le]
  · funext y
    rw [gap,offset,Real.sq_sqrt hv.le,div_div,mul_comm v]

omit [Fintype S] in
theorem sharp_margin (L : List S) (nd : L.Nodup) (o : S → Y) (v κ : ℝ)
    (hv : 0 < v) (seed : S) :
    ∃ γ : ℝ, 0 < γ ∧ IsLeast (Set.range (gap L o v)) γ ∧
      ∀ s ∈ L, Result (qv L o v (realVec (Physical.phi s))) (rho L v) κ γ (o s) := by
  obtain ⟨c, _, hc⟩ := Finset.exists_min_image Finset.univ (gap L o v)
    ⟨o seed, Finset.mem_univ _⟩
  let γ := gap L o v c
  have hg : 0 < γ := div_pos (by norm_num) (mul_pos hv
    (radius_pos _ _ (Physical.readout_nonzero L o c)))
  have lower (y : Y) : γ ≤ gap L o v y := hc y (Finset.mem_univ _)
  refine ⟨γ,hg,⟨⟨c,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨y,rfl⟩
    exact lower y
  intro s hs
  let q := qv L o v (realVec (Physical.phi s))
  obtain ⟨eq,th,go⟩ := covariance L o v hv (realVec (Physical.phi s))
  have form (y : Y) : q y = if o s = y then rho L v - gap L o v y
      else rho L v + gap L o v y := by
    unfold q
    rw [eq,th,go,quadratic_eq L nd o _ s hs]
  have pass : q (o s) ≤ rho L v - γ := by
    rw [form, if_pos rfl]
    exact sub_le_sub_left (lower (o s)) _
  have reject (y : Y) (hy : y ≠ o s) : rho L v + γ ≤ q y := by
    rw [form, if_neg (Ne.symm hy)]
    exact add_le_add le_rfl (lower y)
  have lead (y : Y) (hy : y ≠ o s) : γ ≤ score q κ (o s) - score q κ y := by
    unfold score
    linarith [reject y hy]
  have win (y : Y) (hy : y ≠ o s) : score q κ y < score q κ (o s) := by
    linarith [lead y hy]
  exact ⟨pass,reject,lead,accept q _ _ _ (le_trans pass (sub_le_self _ hg.le)) win,
    fun τ h => accept q τ _ _ h win⟩

/-- The actual group type contains no group for a silent label. -/
def emitted (visible : Y → Prop) [DecidablePred visible] (y : Y) :
    Option {c // visible c} :=
  if h : visible y then some ⟨y,h⟩ else none

omit [DecidableEq Y] in
theorem visible_decision {q : Y → ℝ} {ρ κ γ : ℝ} {y : Y}
    (hg : 0 < γ) (r : Result q ρ κ γ y)
    (visible : Y → Prop) [DecidablePred visible] :
    let d := fun c : {c // visible c} => q c.val
    select d (fun _ => ρ) (score d κ) = emitted visible y := by
  intro d
  apply Protocol.strict_decodes (select_valid _ _ _)
  unfold emitted
  split
  · rename_i h
    refine ⟨r.pass.trans (sub_le_self _ hg.le),?_⟩
    intro c ne _
    have hn : c.val ≠ y := fun e => ne (Subtype.ext e)
    exact sub_pos.mp (lt_of_lt_of_le hg (r.lead c.val hn))
  · rename_i h
    intro c
    have hn : c.val ≠ y := fun e => h (e ▸ c.property)
    exact lt_of_lt_of_le (lt_add_of_pos_right _ hg) (r.reject c.val hn)

/-- Theorem 4.7. The same positive minimum works simultaneously for every
word, every bounded noise sequence and every choice of suppressed labels. -/
theorem theorem_4_7 (M : Machine A Y S) (L : List S) (nd : L.Nodup)
    (all : ∀ s, s ∈ L) (v κ : ℝ) (hv : 0 < v) :
    Fintype.card (Option S) = L.length + 1 ∧
    (∀ y, dotR L (center L (Physical.readout L M.out y))
      (center L (Physical.readout L M.out y)) = 1) ∧
    ∃ γ : ℝ, 0 < γ ∧ IsLeast (Set.range (gap L M.out v)) γ ∧
      ∀ w : List (A × RVec S), (∀ p ∈ w, ∀ i, |p.2 i| ≤ 1) →
        let h := run (Bridge.perturbed L M.step) (realVec (Physical.phi M.root)) w
        let q := qv L M.out v h
        let y := M.eval (w.map Prod.fst)
        h = realVec (Physical.phi (run M.step M.root (w.map Prod.fst))) ∧
        (∀ c, gaussian L (Real.sqrt v) h (Physical.readout L M.out c) =
          Real.exp (score q κ c - κ)) ∧
        Result q (rho L v) κ γ y ∧
        ∀ (visible : Y → Prop) [DecidablePred visible],
          let d := fun c : {c // visible c} => q c.val
          select d (fun _ => rho L v) (score d κ) = emitted visible y := by
  obtain ⟨γ,hg,least,read⟩ := sharp_margin L nd M.out v κ hv M.root
  refine ⟨Bridge.node_count L nd all,fun y => unit_center _ _ (Physical.readout_nonzero L M.out y),
    γ,hg,least,?_⟩
  intro w bound h q y
  have trace := boundary_run L nd all M.step M.root w bound
  have r : Result q (rho L v) κ γ y := by
    unfold q h
    rw [trace]
    exact read _ (all _)
  refine ⟨trace,?_,r,fun visible _ => visible_decision hg r visible⟩
  intro c
  unfold q
  rw [(covariance L M.out v hv h).1]
  exact activation_eq _ _ _ _ _ _

end Compiler

section Sample
variable {m C k K n : ℕ}

theorem prefix_count (D : Finset (History m)) :
    (prefixes D).card ≤ 1 + ∑ w ∈ D, w.length := by
  let nonempty := fun w : History m => w.inits.toFinset.erase []
  have cover : prefixes D ⊆ insert [] (D.biUnion nonempty) := by
    intro p hp
    by_cases h : p = []
    · exact Finset.mem_insert.mpr (Or.inl h)
    obtain ⟨w,hw,hw'⟩ := Finset.mem_biUnion.mp ((Finset.mem_insert.mp hp).resolve_left h)
    exact Finset.mem_insert.mpr (Or.inr
      (Finset.mem_biUnion.mpr ⟨w,hw,Finset.mem_erase.mpr ⟨h,hw'⟩⟩))
  have bound (w : History m) : (nonempty w).card ≤ w.length := by
    have nil : [] ∈ w.inits.toFinset :=
      List.mem_toFinset.mpr ((List.mem_inits _ _).mpr ⟨w,by simp⟩)
    have cnt := List.toFinset_card_le w.inits
    rw [List.length_inits] at cnt
    unfold nonempty
    rw [Finset.card_erase_of_mem nil]
    omega
  exact (Finset.card_le_card cover).trans ((Finset.card_insert_le _ _).trans (by
    rw [Nat.add_comm]
    exact Nat.add_le_add_left (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum (fun w _ => bound w))) 1))

/-- Corollary 4.1, on a finite set of distinct words. A function on the set
describes all prescribed answers, with no assumptions outside the set. -/
theorem corollary_4_1 (D : Finset (History m)) (f : ↥D → Fin C)
    (y₀ : Fin C) (v κ : ℝ) (hv : 0 < v) :
    let M := FiniteDomain.machine D f y₀
    let L := FiniteDomain.states D
    Fintype.card (Option ↥(prefixes D)) = (prefixes D).card + 1 ∧
    (prefixes D).card + 1 ≤ 2 + ∑ w ∈ D, w.length ∧
    ∃ γ : ℝ, 0 < γ ∧
      (∀ w : ↥D,
        let h := run (Bridge.step L M.step) (realVec (Physical.phi M.root)) w.val
        Result (qv L M.out v h) (rho L v) κ γ (f w)) ∧
      ∀ w : List (Fin m × RVec ↥(prefixes D)),
        (∀ p ∈ w, ∀ i, |p.2 i| ≤ 1) → ∀ hw : w.map Prod.fst ∈ D,
        let h := run (Bridge.perturbed L M.step) (realVec (Physical.phi M.root)) w
        Result (qv L M.out v h) (rho L v) κ γ (f ⟨_, hw⟩) := by
  intro M L
  have nd : L.Nodup := Finset.nodup_toList _
  have all (s : ↥(prefixes D)) : s ∈ L := Finset.mem_toList.mpr (Finset.mem_univ _)
  obtain ⟨γ,hg,_,read⟩ := sharp_margin L nd M.out v κ hv M.root
  have count := prefix_count D
  refine ⟨by simp,by omega,γ,hg,?_,?_⟩
  · intro w
    dsimp only
    rw [Bridge.run_encoded L nd all]
    have eq : M.eval w.val = f w := FiniteDomain.exact_fit D f y₀ _ w.property
    rw [← eq]
    exact read _ (all _)
  · intro w bound hw
    dsimp only
    rw [boundary_run L nd all M.step M.root w bound,← FiniteDomain.exact_fit D f y₀ _ hw]
    exact read _ (all _)

/-- This physical prediction uses only the selected transition table, its
output map, the input word and the fixed scale and bias. -/
def prediction (t : Table m C k) (v κ : ℝ) (w : History m) : Option (Fin C) :=
  let M := machine t
  let L := List.finRange k
  let h := run (Bridge.step L M.step) (realVec (Physical.phi M.root)) w
  let q := qv L M.out v h
  select q (fun _ => rho L v) (score q κ)

theorem prediction_eq (t : Table m C k) (v κ : ℝ) (hv : 0 < v) :
    prediction t v κ = some ∘ (machine t).eval := by
  let L := List.finRange k
  have nd : L.Nodup := List.nodup_finRange k
  have all : ∀ s, s ∈ L := by simp [L]
  obtain ⟨_,_,_,read⟩ := sharp_margin L nd (machine t).out v κ hv (machine t).root
  funext w
  unfold prediction
  dsimp only
  rw [Bridge.run_encoded L nd all]
  exact (read _ (all _)).actual.selected

/-- The minimum batch table can be deployed with k+1 dynamics coordinates. -/
theorem deploy_least (D : Finset (History m)) (F : History m → Fin C)
    (v κ : ℝ) (hv : 0 < v) :
    ∃ k ≤ (prefixes D).card, ∃ t : Table m C k, Least F D t ∧
      Fintype.card (Option (Fin k)) = k + 1 ∧
      ∀ w ∈ D, prediction t v κ w = some (F w) := by
  obtain ⟨k,hk,t,small⟩ := attainable F D
  refine ⟨k,hk,t,small,by simp,?_⟩
  intro w hw
  rw [prediction_eq t v κ hv,Function.comp_apply,small.1 w hw]

/-- Theorem 4.12 with pairwise probe agreement, independent of sample order. -/
theorem certified_bipolar (D : Finset (History m)) (F : History m → Fin C)
    (truth : ∃ h : Model m C K, predict h = F)
    (test : Observation.Agreement K D (fun w => F w.val))
    (t : Table m C k) (small : Least F D t) (v κ : ℝ) (hv : 0 < v) :
    k ≤ K ∧ Fintype.card (Option (Fin k)) = k + 1 ∧
    (∀ w, prediction t v κ w = some (F w)) ∧
    ∀ w : List (Fin m × RVec (Fin k)), (∀ p ∈ w, ∀ i, |p.2 i| ≤ 1) →
      let M := machine t
      let L := List.finRange k
      let h := run (Bridge.perturbed L M.step) (realVec (Physical.phi M.root)) w
      let q := qv L M.out v h
      select q (fun _ => rho L v) (score q κ) = some (F (w.map Prod.fst)) := by
  obtain ⟨hk,eq⟩ := Observation.certified_physical D F truth test t small
  rw [physical_eq] at eq
  refine ⟨hk,by simp,?_,?_⟩
  · intro w
    rw [prediction_eq t v κ hv,eq]
    rfl
  intro w bound M L
  have nd : L.Nodup := List.nodup_finRange k
  have all : ∀ s, s ∈ L := by simp [L]
  obtain ⟨_,_,_,_,_,read⟩ := theorem_4_7 M L nd all v κ hv
  rw [← eq]
  exact (read w bound).2.2.1.actual.selected

theorem theorem_4_12 (D : Finset (History m)) (F : History m → Fin C)
    (truth : ∃ h : Model m C K, predict h = F)
    (cover : ∀ w, w.length ≤ 2*K-2 → w ∈ D)
    (t : Table m C k) (small : Least F D t) (v κ : ℝ) (hv : 0 < v) :
    k ≤ K ∧ Fintype.card (Option (Fin k)) = k + 1 ∧
    ∀ w, prediction t v κ w = some (F w) := by
  obtain ⟨hk,size,all,_⟩ := certified_bipolar D F truth
    (Observation.complete_coverage D _ cover) t small v κ hv
  exact ⟨hk,size,all⟩

theorem prediction_risk (D : Law (History m)) (F : History m → Fin C)
    (t : Table m C k) (v κ : ℝ) (hv : 0 < v) :
    risk D (some ∘ F) (prediction t v κ) = risk D F (machine t).eval := by
  rw [prediction_eq t v κ hv]
  simp [risk]

theorem iid_minimum_bipolar {D : Law (History m)} {P : Law (Fin n → History m)}
    (iid : IID D P) {F : History m → Fin C}
    (truth : ∃ h : Model m C K, predict h = F) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hn : (Real.log (modelCount m C K) + Real.log (1 / δ)) / ε ≤ (n : ℝ))
    (v κ : ℝ) (hv : 0 < v) :
    P.mass {s | ∃ k, ∃ t : Table m C k, Least F (observed s) t ∧
                    ε < risk D (some ∘ F) (prediction t v κ)} ≤ δ := by
  simp only [prediction_risk _ _ _ _ _ hv]
  have h := iid_minimum_physical iid truth hε hδ hn
  simp only [physical_eq] at h
  exact h

end Sample
end RC.BatchPhysical
