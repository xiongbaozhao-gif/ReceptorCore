import Batch
import KPlus
import Protocol

/-! No call to the ordered learner. For unordered samples the construction
below minimizes the finite transition table size without knowing K. Every
minimum, even if ties are broken after seeing the data, has the stated bound.
The predictor in the conclusion reads the k+C physical state. -/
set_option autoImplicit false
noncomputable section
namespace RC.SampleLink
open RC.Risk RC.KPlus
variable {m C k K n : ℕ}

def Least (F : History m → Fin C) (W : Finset (History m)) (t : Table m C k) : Prop :=
  (∀ w ∈ W, (machine t).eval w = F w) ∧
  ∀ j, ∀ t' : Table m C j, (∀ w ∈ W, (machine t').eval w = F w) → k ≤ j

theorem attainable (F : History m → Fin C) (W : Finset (History m)) :
    ∃ k ≤ (Batch.prefixes W).card, ∃ t : Table m C k, Least F W t := by
  obtain ⟨h,fit,small⟩ := Batch.minimum_table W F (F [])
  exact ⟨_,h.1.isLt,h.2,fit,small⟩

/-- The minimizer predicate itself reads labels only on the batch. -/
theorem batch_only {F G : History m → Fin C} {W : Finset (History m)} (t : Table m C k)
    (agree : ∀ w ∈ W, F w = G w) : Least F W t ↔ Least G W t := by
  have same (j) (u : Table m C j) :
      (∀ w ∈ W, (machine u).eval w = F w) ↔ (∀ w ∈ W, (machine u).eval w = G w) :=
    ⟨fun h w hw => (h w hw).trans (agree w hw),
     fun h w hw => (h w hw).trans (agree w hw).symm⟩
  exact ⟨fun h => ⟨(same k t).mp h.1,fun j u f => h.2 _ _ ((same j u).mpr f)⟩,
    fun h => ⟨(same k t).mpr h.1,fun j u f => h.2 _ _ ((same j u).mp f)⟩⟩

/-- Center 1, variance 1, threshold 0. A class passes precisely at its center. -/
def read (h : Vec (Fin k) (Fin C)) (fallback : Fin C) : Fin C := by
  classical
  exact if e : ∃ y, squareError h y = 0 then Classical.choose e else fallback

def physical (t : Table m C k) (w : History m) :=
  read (terminal (machine t) w) ((machine t).out (machine t).root)

theorem physical_eq (t : Table m C k) : physical t = (machine t).eval := by
  funext w
  have e := correct_error (machine t) w
  have ex : ∃ y, squareError (terminal (machine t) w) y = 0 := ⟨_,e⟩
  unfold physical read
  rw [dif_pos ex]
  by_contra ne
  exact one_ne_zero ((wrong_error (machine t) w _ ne).symm.trans (Classical.choose_spec ex))

theorem threshold_semantics (t : Table m C k) (w : History m) :
    let q := squareError (terminal (machine t) w)
    RC.Protocol.Strict q (fun _ => 0) (fun c => -q c/2) (some (physical t w)) := by
  rw [physical_eq]
  intro q
  refine ⟨(correct_error _ _).le,?_⟩
  intro c ne h
  change squareError (terminal (machine t) w) c ≤ 0 at h
  rw [wrong_error _ _ _ ne] at h
  exact False.elim ((not_le_of_gt zero_lt_one) h)

/-- Deterministic identification on an arbitrary legal language. -/
theorem identify_physical {F : History m → Fin C} {W : Finset (History m)}
    {legal : Set (History m)} (obs : (W : Set (History m)) ⊆ legal)
    (truth : ∃ h : Model m C K, ∀ x ∈ legal, predict h x = F x)
    (sep : Separates (predict (m := m) (C := C) (K := K)) F legal W)
    (t : Table m C k) (small : Least F W t) :
    k ≤ K ∧ ∀ w ∈ legal, physical t w = F w := by
  rw [physical_eq]
  have h := identify_minimal F legal W obs truth sep (machine t) small.1
    (by simpa only [Fintype.card_fin] using small.2)
  simpa only [Fintype.card_fin] using h

def observed (s : Fin n → History m) := Finset.univ.image s

/-- The law is on the actual draw (with multiplicity); only the fit relation
uses a set. The learner need not know the true capacity bound. -/
theorem iid_minimum_physical {D : Law (History m)} {P : Law (Fin n → History m)}
    (iid : IID D P) {F : History m → Fin C}
    (truth : ∃ h : Model m C K, predict h = F) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hn : (Real.log (modelCount m C K) + Real.log (1 / δ)) / ε ≤ (n : ℝ)) :
    P.mass {s | ∃ k, ∃ t : Table m C k, Least F (observed s) t ∧
                    ε < risk D F (physical t)} ≤ δ := by
  obtain ⟨H,truth⟩ := truth
  have hC := Nat.zero_lt_of_lt (F []).isLt
  have hK := Nat.zero_lt_of_lt H.1.isLt
  apply le_trans _ (equation_4_10 iid F hC hK hε hδ hn)
  apply P.mono
  rintro s ⟨j,t,small,bad⟩
  have hk : j ≤ K := (small.2 _ H.2 (fun x _ => congrFun truth x)).trans H.1.isLt
  obtain ⟨h,e⟩ := numbered (K := K) (machine t) (by rwa [Fintype.card_fin])
  rw [physical_eq] at bad
  refine ⟨h,?_,?_⟩
  · rw [e]
    exact fun i => small.1 _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  · rwa [e]
end RC.SampleLink
