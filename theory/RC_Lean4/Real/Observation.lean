import SampleLink
import RC.Generalization

/-! Testing the deterministic identifiability premise using only the labelled
sample, an upper bound and predictions on finitely many unlabelled probes. -/
set_option autoImplicit false
namespace RC.Observation
open RC.Risk RC.SampleLink
variable {m C K k : ℕ}

theorem separates_iff {H X Y : Type} (p : H → X → Y) (F : X → Y) (legal seen : Set X) :
    Separates p F legal seen ↔
    ∀ h, (∀ x ∈ seen, p h x = F x) → ∀ x ∈ legal, p h x = F x := by
  refine ⟨fun sep h fit => identified sep h fit, ?_⟩
  rintro good h ⟨x,hx,bad⟩
  by_contra hf
  exact bad (good h (fun u hu => Classical.byContradiction (fun ne => hf ⟨u,hu,ne⟩)) x hx)

/-- Both the candidate set and the probe set have Fintype instances. -/
abbrev Probe (m K : ℕ) := Σ n : Fin (2*K-2+1), Fin n.val → Fin m

def fits (W : Finset (History m)) (y : ↥W → Fin C) (h : Model m C K) : Prop :=
  ∀ w : ↥W, predict h w.val = y w

def Agreement (K : ℕ) (W : Finset (History m)) (y : ↥W → Fin C) : Prop :=
  ∀ h g : Model m C K, fits W y h → fits W y g →
    ∀ w : Probe m K, predict h (List.ofFn w.2) = predict g (List.ofFn w.2)

theorem probes_agree (h g : Model m C K)
    (same : ∀ w : Probe m K, predict h (List.ofFn w.2) = predict g (List.ofFn w.2)) :
    predict h = predict g := by
  apply machines_agree (machine h.2) (machine g.2) (List.finRange _) (List.finRange _)
    (by simp) (by simp)
  intro w hw
  simp only [List.length_finRange] at hw
  have hl : w.length < 2*K-2+1 := by
    have hi := h.1.isLt
    have gi := g.1.isLt
    omega
  have eq := same ⟨⟨w.length,hl⟩,w.get⟩
  change predict h (List.ofFn w.get) = predict g (List.ofFn w.get) at eq
  rwa [List.ofFn_get] at eq

theorem complete_coverage (W : Finset (History m)) (y : ↥W → Fin C)
    (cover : ∀ w, w.length ≤ 2*K-2 → w ∈ W) : Agreement K W y := by
  intro h g hf gf w
  have mem : List.ofFn w.2 ∈ W := cover _ (by rw [List.length_ofFn];exact Nat.le_of_lt_succ w.1.isLt)
  exact (hf ⟨_,mem⟩).trans (gf ⟨_,mem⟩).symm

theorem agreement_iff (W : Finset (History m)) (F : History m → Fin C)
    (truth : ∃ h : Model m C K, predict h = F) :
    Agreement K W (fun w => F w.val) ↔
    Separates (predict (m := m) (C := C) (K := K)) F Set.univ (W : Set (History m)) := by
  obtain ⟨t,ht⟩ := truth
  rw [separates_iff]
  constructor
  · intro test h hf x _
    have e := probes_agree h t (test h t (fun w => hf _ w.property) (fun w => congrFun ht w.val))
    exact congrFun (e.trans ht) x
  · intro sep h g hf gf w
    have sound (z : Model m C K) (hz : fits W (fun u => F u.val) z) :=
      sep z (fun x hx => hz ⟨x,hx⟩) (List.ofFn w.2) (Set.mem_univ _)
    exact (sound h hf).trans (sound g gf).symm

theorem certified_physical (W : Finset (History m)) (F : History m → Fin C)
    (truth : ∃ h : Model m C K, predict h = F)
    (test : Agreement K W (fun w => F w.val))
    (t : Table m C k) (small : Least F W t) : k ≤ K ∧ physical t = F := by
  obtain ⟨h,e⟩ := truth
  have sep := (agreement_iff W F ⟨h,e⟩).mp test
  obtain ⟨b,acc⟩ := identify_physical (Set.subset_univ (W : Set (History m)))
    ⟨h,fun x _ => congrFun e x⟩ sep t small
  exact ⟨b,funext fun x => acc x (Set.mem_univ _)⟩

end RC.Observation
