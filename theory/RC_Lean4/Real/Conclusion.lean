import RC.Deployment
import RealGaussian
/-! The exact real Gaussian readout of the trained weights, after each prefix.
The teacher, expected class, and class enumeration do not occur in the step map. -/
set_option autoImplicit false
namespace RC.RealGaussian
open RC.Online RC.Physical
variable {A Y : Type} [DecidableEq A] [DecidableEq Y]
variable (C : Alphabet A) (F : Wd A → Y) (n : Nat)

/-- Every noisy trajectory on an observed word is correct. Once coverage
is sufficient, this also holds for every unseen word of every length. -/
theorem trained_gaussian (σ : ℝ) (hσ : 0 < σ)
    (w : List (A × RVec (Live C F n)))
    (noise : ∀ p ∈ w, ∀ i, |p.2 i| < 1)
    (enough : C.code (w.map Prod.fst) ≤ n ∨
      ∃ classes : List (Behavior F), (∀ c, c ∈ classes) ∧ cutoff C classes.length ≤ n)
    (y : Y) (wrong : y ≠ F (w.map Prod.fst)) :
    let L := (namesAt C F n).attach
    let M := deployed C F n
    let h := run (noisy L M.step) (realVec (phi M.root)) w
    gaussian L σ h (readout L M.out y) <
    gaussian L σ h (readout L M.out (F (w.map Prod.fst))) := by
  have ans : (deployed C F n).eval (w.map Prod.fst) = F (w.map Prod.fst) := by
    rcases enough with seen|⟨cls,cover,hn⟩
    · exact taught C F n _ seen
    · rw [deployed_eval,all_lengths C F cls cover n hn]
  have diff : y ≠ (deployed C F n).eval (w.map Prod.fst) := by rwa [ans]
  have win := real_gaussian_realization (deployed C F n) (namesAt C F n).attach
    (attach_nodup _ (theorem_three C F n).valid.nd) (attach_cover _) σ hσ w noise y diff
  rw [ans] at win
  exact win
end RC.RealGaussian
