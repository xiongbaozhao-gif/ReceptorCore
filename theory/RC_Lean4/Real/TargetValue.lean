import JointObjective
import Mathlib.Data.EReal.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! In §3.1.3 the two levels of minimization need not attain their infima.
Fix the structure. Phi is the *whole* trajectory, including all experiences.
This applies to the quadratic cost in the paper and any real cost. -/
set_option autoImplicit false
noncomputable section
namespace RC.TargetValue
variable {P H : Type} (legal : P → Prop) (Φ : P → H) (C : P → ℝ) (B : H → Prop)

def fiber (h : H) := {p | legal p ∧ Φ p = h}
def value (h : H) : EReal := ⨅ p : ↥(fiber legal Φ h), (C p.val : EReal)
def cost : EReal := ⨅ p : {p // legal p ∧ B (Φ p)}, (C p.val : EReal)
def search : EReal := ⨅ h : {h // B h}, value legal Φ C h.val

theorem realization_iff (h : H) :
    (fiber legal Φ h).Nonempty ∧ B h ↔ ∃ p, legal p ∧ Φ p = h ∧ B (Φ p) := by
  constructor
  · rintro ⟨⟨p,hp,eq⟩,hb⟩
    exact ⟨p,hp,eq,eq.symm ▸ hb⟩
  · rintro ⟨p,hp,eq,hb⟩
    exact ⟨⟨p,hp,eq⟩,eq ▸ hb⟩

theorem value_le {p : P} (hp : legal p) :
    value legal Φ C (Φ p) ≤ (C p : EReal) :=
  iInf_le (fun z : ↥(fiber legal Φ (Φ p)) => (C z.val : EReal)) ⟨p,hp,rfl⟩

theorem infinite_iff (h : H) :
    value legal Φ C h = ⊤ ↔ ¬ (fiber legal Φ h).Nonempty := by
  constructor
  · rintro hv ⟨p,hp,eq⟩
    rw [← eq] at hv
    exact (EReal.coe_ne_top (C p)) (top_unique (hv ▸ value_le legal Φ C hp))
  · intro no
    exact top_unique (le_iInf fun p => (no ⟨p.val,p.property⟩).elim)

theorem search_eq : search legal Φ C B = cost legal Φ C B := by
  apply le_antisymm
  · apply le_iInf
    intro p
    exact (iInf_le (fun t : {h // B h} => value legal Φ C t.val) ⟨Φ p.val,p.property.2⟩).trans
      (value_le legal Φ C p.property.1)
  · apply le_iInf
    intro h
    apply le_iInf
    intro p
    have hb : B (Φ p.val) := by rw [p.property.2]; exact h.property
    exact iInf_le (fun q : {p // legal p ∧ B (Φ p)} => (C q.val : EReal))
      ⟨p.val,p.property.1,hb⟩

theorem optimal_iff (p : P) (hp : legal p) (hb : B (Φ p)) :
    (∀ q, legal q → B (Φ q) → C p ≤ C q) ↔
    (value legal Φ C (Φ p) = C p ∧
      ∀ h, B h → value legal Φ C (Φ p) ≤ value legal Φ C h) := by
  constructor
  · intro best
    have low (h) (ok : B h) : (C p : EReal) ≤ value legal Φ C h :=
      le_iInf fun q => EReal.coe_le_coe_iff.mpr (best _ q.property.1
        (show B (Φ q.val) by rw [q.property.2];exact ok))
    exact ⟨le_antisymm (value_le legal Φ C hp) (low _ hb),
      fun h hh => (value_le legal Φ C hp).trans (low _ hh)⟩
  · rintro ⟨eq,low⟩ q hq h
    exact EReal.coe_le_coe_iff.mp (eq ▸ (low _ h).trans (value_le legal Φ C hq))

/-- Even an outer argmin is not a parameter witness unless its fiber attains
the value. If it is attained this is sufficient, and no other fiber needs it. -/
theorem realize_best (h : H) (hb : B h)
    (minimizes : ∀ x, B x → value legal Φ C h ≤ value legal Φ C x)
    (attain : ∃ p ∈ fiber legal Φ h, value legal Φ C h = (C p : EReal)) :
    ∃ p, legal p ∧ Φ p = h ∧ ∀ q, legal q → B (Φ q) → C p ≤ C q := by
  obtain ⟨p,⟨hp,eq⟩,ha⟩ := attain
  subst h
  exact ⟨p,hp,rfl,(optimal_iff legal Φ C B p hp hb).mpr ⟨ha,minimizes⟩⟩
end RC.TargetValue

namespace RC.TransferProduct
variable {R A : Type} [Ring R]
/-- Chronological composition, with the last factor on the left. -/
def product (T : A → R) : List A → R
  | [] => 1
  | a::w => product T w * T a

/-- G is the modified machine, F the original one. The running prefix
matrix P uses G. Every outgoing suffix uses F. -/
def terms (F G : A → R) (P : R) : List A → List R
  | [] => []
  | a::w => (product F w * (G a - F a) * P) :: terms F G (G a * P) w

theorem expand (F G : A → R) (P : R) (w : List A) :
    (terms F G P w).sum = product G w * P - product F w * P := by
  induction w generalizing P with
  | nil => simp [terms,product]
  | cons a w ih =>
    rw [terms,List.sum_cons,ih,product,product,mul_sub,sub_mul,← mul_assoc]
    rw [add_comm,← mul_assoc,sub_add_sub_cancel]

theorem telescoping (F G : A → R) (w : List A) :
    product G w - product F w = (terms F G 1 w).sum := by
  rw [expand,mul_one,mul_one]
end RC.TransferProduct
