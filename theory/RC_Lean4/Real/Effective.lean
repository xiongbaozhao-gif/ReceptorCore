import RationalRC
import Mathlib.Computability.Primrec

/-! Computability direction of §4.4.6. Represent a rational by three naturals,
(a-b)/d with d positive. No floating-point decision or real-number oracle. -/
set_option autoImplicit false
namespace RC.Effective
open RC.Rational

variable {X : Type} [Primcodable X]
def Represents (f : X → ℚ) : Prop :=
  ∃ a b d : X → ℕ, Primrec a ∧ Primrec b ∧ Primrec d ∧ ∀ x, 0 < d x ∧
    f x = ((a x : ℚ) - b x) / d x

variable {f g : X → ℚ}
theorem constant (q : ℚ) : Represents (fun _ : X => q) := by
  refine ⟨fun _ => q.num.toNat,fun _ => (-q.num).toNat,fun _ => q.den,
    Primrec.const _,Primrec.const _,Primrec.const _,fun _ => ⟨q.den_pos,?_⟩⟩
  have he : (q.num.toNat : ℚ) - (-q.num).toNat = q.num := by
    exact_mod_cast (show (q.num.toNat : ℤ) - (-q.num).toNat = q.num by omega)
  rw [he,Rat.num_div_den]

theorem Represents.add (a : Represents f) (b : Represents g) :
    Represents (fun x => f x + g x) := by
  obtain ⟨p,q,r,hp,hq,hr,ha⟩ := a
  obtain ⟨u,v,w,hu,hv,hw,hb⟩ := b
  refine ⟨_,_,_,Primrec.nat_add.comp (Primrec.nat_mul.comp hp hw) (Primrec.nat_mul.comp hu hr),
    Primrec.nat_add.comp (Primrec.nat_mul.comp hq hw) (Primrec.nat_mul.comp hv hr),
    Primrec.nat_mul.comp hr hw,fun x => ⟨Nat.mul_pos (ha x).1 (hb x).1,?_⟩⟩
  dsimp only
  have nr : (r x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ha x).1.ne'
  have nw : (w x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hb x).1.ne'
  rw [(ha x).2,(hb x).2]
  push_cast
  apply (eq_div_iff (mul_ne_zero nr nw)).2
  rw [add_mul, ← mul_assoc,div_mul_cancel₀ _ nr,mul_comm (r x : ℚ),← mul_assoc,div_mul_cancel₀ _ nw]
  ring

theorem Represents.mul (a : Represents f) (b : Represents g) :
    Represents (fun x => f x * g x) := by
  obtain ⟨p,q,r,hp,hq,hr,ha⟩ := a
  obtain ⟨u,v,w,hu,hv,hw,hb⟩ := b
  refine ⟨_,_,_,Primrec.nat_add.comp (Primrec.nat_mul.comp hp hu) (Primrec.nat_mul.comp hq hv),
    Primrec.nat_add.comp (Primrec.nat_mul.comp hp hv) (Primrec.nat_mul.comp hq hu),
    Primrec.nat_mul.comp hr hw,fun x => ⟨Nat.mul_pos (ha x).1 (hb x).1,?_⟩⟩
  dsimp only
  rw [(ha x).2,(hb x).2,div_mul_div_comm]
  push_cast
  ring

theorem Represents.le (a : Represents f) (b : Represents g) :
    PrimrecPred (fun x => f x ≤ g x) := by
  obtain ⟨p,q,r,hp,hq,hr,ha⟩ := a
  obtain ⟨u,v,w,hu,hv,hw,hb⟩ := b
  have rel := Primrec.nat_le.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hp hw) (Primrec.nat_mul.comp hv hr))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hu hr) (Primrec.nat_mul.comp hq hw))
  have eq : (fun x => f x ≤ g x) =
      (fun x => p x * w x + v x * r x ≤ u x * r x + q x * w x) := by
    funext x
    apply propext
    rw [(ha x).2,(hb x).2,div_le_div_iff₀ (Nat.cast_pos.mpr (ha x).1) (Nat.cast_pos.mpr (hb x).1)]
    rw [← Nat.cast_le (α := ℚ)]
    push_cast
    constructor <;> intro h <;> linarith
  exact PrimrecPred.of_eq rel (fun x => Iff.of_eq (congrFun eq x).symm)

theorem branch {p : X → Prop} [DecidablePred p] (hp : PrimrecPred p)
    (a : Represents f) (b : Represents g) :
    Represents (fun x => if p x then f x else g x) := by
  obtain ⟨i,j,k,hi,hj,hk,ha⟩ := a
  obtain ⟨u,v,w,hu,hv,hw,hb⟩ := b
  refine ⟨_,_,_,Primrec.ite hp hi hu,Primrec.ite hp hj hv,Primrec.ite hp hk hw,fun x => ?_⟩
  by_cases h : p x
  · simpa only [if_pos h] using ha x
  · simpa only [if_neg h] using hb x

theorem Represents.clipped (a : Represents f) : Represents (fun x => clip (f x)) := by
  have b : Represents (fun x => max (-1) (f x)) := by
    simp only [max_def]
    exact branch ((constant _).le a) a (constant _)
  simp only [clip,min_def]
  exact branch ((constant _).le b) (constant _) b

theorem sum {I : Type} [Fintype I] (a : I → X → ℚ) (ha : ∀ i, Represents (a i)) :
    Represents (fun x => ∑ i, a i x) := by
  classical
  suffices ∀ s : Finset I, Represents (fun x => ∑ i ∈ s, a i x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact constant _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i).add ih

variable {I A : Type} [Fintype I] [Fintype A]
def advance (W : I → Vec I) (E : I → Vec A) (B : A → I → Vec I)
    (h : Vec I) (u : Vec A) (i : I) :=
  clip ((∑ j, W i j * h j) + ∑ a, (E i a + ∑ j, B a i j * h j) * u a)

theorem full_step (W : I → Vec I) (E : I → Vec A) (B : A → I → Vec I)
    (h : X → Vec I) (u : X → Vec A) (hh : ∀ i, Represents (fun x => h x i))
    (hu : ∀ a, Represents (fun x => u x a)) (i : I) :
    Represents (fun x => advance W E B (h x) (u x) i) := by
  apply Represents.clipped
  apply Represents.add
  · exact sum (fun j x => W i j * h x j) (fun j => (constant _).mul (hh j))
  · apply sum (fun a x => (E i a + ∑ j, B a i j * h x j) * u x a)
    intro a
    exact ((constant _).add (sum (fun j x => B a i j * h x j)
      (fun j => (constant _).mul (hh j)))).mul (hu a)

end RC.Effective

namespace RC.Effective
open RC.Rational
variable {X I A : Type} [Primcodable X] [Fintype I] [Fintype A]
variable (W : I → Vec I) (E : I → Vec A) (B : A → I → Vec I)

def run (h : X → Vec I) (u : ℕ → X → Vec A) : ℕ → X → Vec I
  | 0 => h
  | t+1 => fun x => advance W E B (run h u t x) (u t x)

theorem finite_steps (h : X → Vec I) (u : ℕ → X → Vec A)
    (hh : ∀ i, Represents (fun x => h x i)) (hu : ∀ t a, Represents (fun x => u t x a))
    (t : ℕ) (i : I) :
    Represents (fun x => run W E B h u t x i) := by
  induction t generalizing i with
  | zero => exact hh i
  | succ t ih => exact full_step W E B _ (u t) ih (hu t) i

theorem rational_threshold (v : I → X → ℚ) (hv : ∀ i, Represents (v i))
    (Q : I → Vec I) (ρ : ℚ) :
    PrimrecPred (fun x => (∑ i, ∑ j, Q i j * v i x * v j x) ≤ ρ) :=
  (sum (fun i x => ∑ j, Q i j * v i x * v j x)
    (fun i => sum (fun j x => Q i j * v i x * v j x)
      (fun j => ((constant _).mul (hv i)).mul (hv j)))).le (constant _)
end RC.Effective
