import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Equations (2.1), (2.2), (3.1). Time is bounded separately for each experience.
The same theta is used in all row tests. The equality below concerns complete
trajectories, not the weaker problem of producing just their last labels. -/
set_option autoImplicit false
noncomputable section
namespace RC.Trajectory
variable {I A J R : Type}

def clip (z : ℝ) : ℝ := min 1 (max (-1) z)

theorem clip_range (z : ℝ) : -1 ≤ clip z ∧ clip z ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem clip_fixed {z : ℝ} (l : -1 ≤ z) (u : z ≤ 1) : clip z = z := by
  rw [clip, max_eq_right l, min_eq_right u]

/-- A row is impossible if its target is outside the cube. -/
def Row (x c h : ℝ) : Prop :=
  (|h| < 1 ∧ x = h - c) ∨ (h = 1 ∧ 1 - c ≤ x) ∨ (h = -1 ∧ x ≤ -1 - c)

theorem clip_preimage (x c h : ℝ) : clip (x + c) = h ↔ Row x c h := by
  constructor
  · rintro rfl
    by_cases lo : x + c ≤ -1
    · rw [clip, max_eq_left lo, min_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Or.inr (Or.inr ⟨rfl,by linarith⟩)
    have ll := le_of_not_ge lo
    by_cases hi : 1 ≤ x + c
    · rw [clip, max_eq_right ll, min_eq_left hi]
      exact Or.inr (Or.inl ⟨rfl,by linarith⟩)
    rw [clip_fixed ll (le_of_not_ge hi)]
    exact Or.inl ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,by ring⟩
  · rintro (⟨a,b⟩ | ⟨rfl,b⟩ | ⟨rfl,b⟩)
    · rw [b, sub_add_cancel]
      exact clip_fixed (abs_lt.mp a).1.le (abs_lt.mp a).2.le
    · exact min_eq_left (le_trans (by linarith : 1 ≤ x + c) (le_max_right _ _))
    · rw [clip, max_eq_left (by linarith : x + c ≤ -1), min_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]

variable [Fintype I] [Fintype A]

def mv (W : I → A → ℝ) (h : A → ℝ) (i : I) : ℝ := ∑ a, W i a * h a

def receive (E : I → A → ℝ) (B : A → I → I → ℝ) (h : I → ℝ) (i : I) (a : A) :=
  E i a + mv (B a) h i

def modulation (B : A → I → I → ℝ) (u : A → ℝ) (h : I → ℝ) (i : I) :=
  ∑ a, u a * mv (B a) h i

theorem receiving_formula (E : I → A → ℝ) (B : A → I → I → ℝ)
    (h : I → ℝ) (u : A → ℝ) (i : I) :
    mv (receive E B h) u i = mv E u i + modulation B u h i := by
  simp only [mv, receive, modulation, add_mul, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem bilinear (B : A → I → I → ℝ) (u v : A → ℝ) (h k : I → ℝ)
    (r : ℝ) (i : I) :
    modulation B (fun a => u a + r*v a) h i =
        modulation B u h i + r * modulation B v h i ∧
    modulation B u (fun j => h j + r*k j) i =
        modulation B u h i + r * modulation B u k i := by
  constructor
  · simp only [modulation, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · have e (a : A) : mv (B a) (fun j => h j + r*k j) i =
        mv (B a) h i + r * mv (B a) k i := by
      simp only [mv, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [modulation, e, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

def drive (W : I → I → ℝ) (E : I → A → ℝ) (B : A → I → I → ℝ)
    (u : A → ℝ) (h : I → ℝ) (i : I) := mv W h i + mv (receive E B h) u i

theorem fixed_input_affine (W : I → I → ℝ) (E : I → A → ℝ) (B : A → I → I → ℝ)
    (u : A → ℝ) (h : I → ℝ) (i : I) :
    drive W E B u h i =
      (∑ j, (W i j + ∑ a, u a * B a i j) * h j) + mv E u i := by
  rw [drive, receiving_formula]
  have hsum : modulation B u h i = ∑ j, (∑ a, u a * B a i j) * h j := by
    simp only [modulation, mv, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hsum]
  simp only [mv, add_mul, Finset.sum_add_distrib]
  ring

theorem affine_piece (W : I → I → ℝ) (E : I → A → ℝ) (B : A → I → I → ℝ)
    (u : A → ℝ) (h : I → ℝ) (i : I) :
    let z := drive W E B u h i
    (z ≤ -1 ∧ clip z = -1) ∨ (-1 ≤ z ∧ z ≤ 1 ∧ clip z = z) ∨
      (1 ≤ z ∧ clip z = 1) := by
  intro z
  rcases le_total z (-1) with l|l
  · exact .inl ⟨l,by rw [clip,max_eq_left l,min_eq_right (by norm_num : (-1:ℝ) ≤ 1)]⟩
  rcases le_total z 1 with v|v
  · exact .inr (.inl ⟨l,v,clip_fixed l v⟩)
  · exact .inr (.inr ⟨v,min_eq_left (le_trans v (le_max_right _ _))⟩)

section Joint
variable [Fintype J]
omit [Fintype I]
variable (init : R → I → ℝ) (b : (J → ℝ) → R → ℕ → (I → ℝ) → I → ℝ)

def trace (θ : J → ℝ) (r : R) : ℕ → I → ℝ
  | 0 => init r
  | t+1 => fun i => clip (b θ r t (trace θ r t) i)

def lin (x θ : J → ℝ) := ∑ j, x j * θ j

theorem exact_trajectory (T : R → ℕ) (H : R → ℕ → I → ℝ)
    (x : R → ℕ → I → J → ℝ) (c : R → ℕ → I → ℝ)
    (start : ∀ r, H r 0 = init r)
    (aff : ∀ θ r t i, t < T r → b θ r t (H r t) i = lin (x r t i) θ + c r t i)
    (legal : Set (J → ℝ)) :
    {θ | θ ∈ legal ∧ ∀ r t, t ≤ T r → trace init b θ r t = H r t} =
    {θ | θ ∈ legal ∧ ∀ r t i, t < T r →
      Row (lin (x r t i) θ) (c r t i) (H r (t+1) i)} := by
  ext θ
  constructor
  · rintro ⟨hl,h⟩
    refine ⟨hl,fun r t i ht => (clip_preimage _ _ _).mp ?_⟩
    have e := congrFun (h r (t+1) ht) i
    simp only [trace, h r t ht.le, aff θ r t i ht] at e
    exact e
  · rintro ⟨hl,h⟩
    refine ⟨hl,?_⟩
    intro r t ht
    induction t with
    | zero => exact (start r).symm
    | succ t ih =>
      funext i
      simp only [trace,ih (Nat.le_of_succ_le ht),aff θ r t i ht]
      exact (clip_preimage _ _ _).mpr (h r t i ht)

theorem linear_halfspaces (x c h : ℝ) (hl : -1 ≤ h) (hu : h ≤ 1) :
    Row x c h ↔ (h ≠ -1 → h-c ≤ x) ∧ (h ≠ 1 → x ≤ h-c) := by
  rw [←clip_preimage]
  constructor
  · intro e
    subst h
    constructor
    · intro ne
      by_cases l : x+c ≤ -1
      · exact False.elim (ne (by rw [clip,max_eq_left l,min_eq_right (by norm_num : (-1:ℝ) ≤ 1)]))
      rw [clip, max_eq_right (le_of_not_ge l)]
      linarith [min_le_right (1:ℝ) (x+c)]
    · intro ne
      by_cases h : 1 ≤ x+c
      · exact False.elim (ne (min_eq_left (le_trans h (le_max_right _ _))))
      rw [clip, min_eq_right (max_le (by norm_num : (-1:ℝ) ≤ 1) (le_of_not_ge h))]
      linarith [le_max_right (-1:ℝ) (x+c)]
  · rintro ⟨l,u⟩
    apply (clip_preimage _ _ _).mpr
    by_cases a : h = -1
    · exact .inr (.inr ⟨a, by have := u (by linarith); linarith⟩)
    by_cases b' : h = 1
    · exact .inr (.inl ⟨b', by have := l a; linarith⟩)
    exact .inl ⟨abs_lt.mpr ⟨lt_of_le_of_ne hl (Ne.symm a),lt_of_le_of_ne hu b'⟩,le_antisymm (u b') (l a)⟩
end Joint

end RC.Trajectory
