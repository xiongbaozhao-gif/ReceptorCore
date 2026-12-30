import EndToEnd
import Batch

/-! Universality on any prescribed finite set of histories.
The teacher supplies a function only on the prescribed words. A default
label witnesses that the output alphabet is nonempty, even when D is empty.
The construction does not impose any behavior on unobserved words. -/
set_option autoImplicit false
noncomputable section
namespace RC.FiniteDomain
open RC.Batch RC.Risk RC.EndToEnd RC.RealGaussian

variable {m C : ℕ} (D : Finset (History m)) (f : ↥D → Fin C) (y₀ : Fin C)

def complete (w : History m) : Fin C := if h : w ∈ D then f ⟨w, h⟩ else y₀

def machine := trie D (complete D f y₀) y₀

def states : List ↥(prefixes D) := Finset.univ.toList

theorem exact_fit (w : History m) (hw : w ∈ D) :
    (machine D f y₀).eval w = f ⟨w, hw⟩ := by
  rw [machine, prefix_fit _ _ _ _ hw, complete, dif_pos hw]

/-- (2.1)-(2.3) with a single fixed network, common initial state and common
threshold for all words in D, including the empty word if prescribed.
Nodes count the dynamic coordinates; readout groups are indexed by Fin C. -/
theorem realize (σ κ : ℝ) (hσ : 0 < σ) :
    let M := machine D f y₀
    let L := states D
    Fintype.card (Option ↥(prefixes D)) = (prefixes D).card + 1 ∧
    (∀ y, dotR L (center L (Physical.readout L M.out y))
                 (center L (Physical.readout L M.out y)) = 1) ∧
    ∃ γ : ℝ, 0 < γ ∧
      (∀ w : ↥D,
        let h := run (Bridge.step L M.step) (realVec (Physical.phi M.root)) w.val
        Result (quadratic L M.out σ h) (threshold L σ) κ γ (f w)) ∧
      ∀ w : List (Fin m × RVec ↥(prefixes D)),
        (∀ p ∈ w, ∀ i, |p.2 i| < 1) → ∀ hw : w.map Prod.fst ∈ D,
        let h := run (Bridge.perturbed L M.step) (realVec (Physical.phi M.root)) w
        let q := quadratic L M.out σ h
        h = realVec (Physical.phi (run M.step M.root (w.map Prod.fst))) ∧
        (∀ y, gaussian L σ h (Physical.readout L M.out y) =
          Real.exp (score q κ y - κ)) ∧
        Result q (threshold L σ) κ γ (f ⟨_, hw⟩) := by
  intro M L
  have nd : L.Nodup := Finset.nodup_toList _
  have all (s : ↥(prefixes D)) : s ∈ L := Finset.mem_toList.mpr (Finset.mem_univ _)
  obtain ⟨γ, hγ, read⟩ := uniform_readout L nd M.out σ κ hσ M.root
  refine ⟨by simp, fun y => unit_center _ _ (Physical.readout_nonzero L M.out y),
    γ, hγ, ?_, ?_⟩
  · rintro ⟨w, hw⟩
    dsimp only
    rw [Bridge.run_encoded L nd all, ← exact_fit D f y₀ w hw]
    exact read _ (all _)
  · intro w noise hw h q
    have trace := Bridge.perturbed_run L nd all M.step M.root w noise
    refine ⟨trace, activation_eq L M.out σ κ h, ?_⟩
    unfold q h
    rw [trace, ← exact_fit D f y₀ _ hw]
    exact read _ (all _)

end RC.FiniteDomain
