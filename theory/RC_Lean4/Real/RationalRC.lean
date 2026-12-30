import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rational saturated layers, compiled to a single synchronous recurrent matrix.
No hypothesis of a universal network is used. -/
set_option autoImplicit false
namespace RC.Rational
variable {I J K L A : Type}

def sat (x : ℚ) := min 1 (max 0 x)
def clip (x : ℚ) := min 1 (max (-1) x)
theorem sat_id {x : ℚ} (h : 0 ≤ x ∧ x ≤ 1) : sat x = x := by
  rw [sat,max_eq_right h.1,min_eq_right h.2]
theorem sat_bot {x : ℚ} (h : x ≤ 0) : sat x = 0 := by
  rw [sat,max_eq_left h,min_eq_right zero_le_one]
theorem sat_top {x : ℚ} (h : 1 ≤ x) : sat x = 1 := by
  rw [sat,max_eq_right (zero_le_one.trans h),min_eq_left h]
theorem sat_box (x : ℚ) : 0 ≤ sat x ∧ sat x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem conjugate (x : ℚ) : clip (2*x-1) = 2*sat x-1 := by
  rcases le_total x 0 with h|h
  · rw [sat_bot h,clip,max_eq_left (by linarith),min_eq_right (by norm_num)];ring
  rcases le_total 1 x with k|k
  · rw [sat_top k,clip,max_eq_right (by linarith),min_eq_left (by linarith)];ring
  rw [sat_id ⟨h,k⟩,clip,max_eq_right (by linarith),min_eq_right (by linarith)]

abbrev Vec (I : Type) := I → ℚ
def enc (x : Vec I) : Vec (Option I)
  | none => 1
  | some i => 2*x i-1

variable [Fintype I] [Fintype A]
def net (W : I → Vec I) (x : Vec I) (i : I) := clip (∑ j, W i j * x j)
def bipolar (W : I → Vec I) (b : Vec I) : Option I → Vec (Option I)
  | none, none => 1
  | none, some _ => 0
  | some i, none => (∑ j, W i j) + 2*b i-1
  | some i, some j => W i j

def activate (W : I → Vec I) (b x : Vec I) (i : I) := sat ((∑ j, W i j*x j)+b i)

theorem physical (W : I → Vec I) (b x : Vec I) :
    net (bipolar W b) (enc x) = enc (activate W b x) := by
  funext i
  cases i with
  | none => simp [net,Fintype.sum_option,bipolar,enc,clip]
  | some i =>
    simp only [net,Fintype.sum_option,bipolar,enc,mul_one,activate]
    rw [← conjugate]
    congr 1
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,Finset.mul_sum]
    rw [mul_add, Finset.mul_sum]
    have e : ∑ j, W i j * (2*x j) = ∑ j, 2 * (W i j * x j) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [e]; ring

def incoming (C : I → Vec A) : Option I → Vec A
  | none => fun _ => 0
  | some i => fun a => 2 * C i a

def drive (W : I → Vec I) (C : I → Vec A) (x : Vec I) (u : Vec A) (i : I) :=
  clip ((∑ j, W i j * x j) + ∑ a, C i a * u a)

def sourceStep (W : I → Vec I) (C : I → Vec A) (b x : Vec I) (u : Vec A) (i : I) :=
  sat ((∑ j, W i j*x j) + ((∑ a, C i a*u a)+b i))

theorem with_input (W : I → Vec I) (C : I → Vec A) (b x : Vec I) (u : Vec A) :
    drive (bipolar W b) (incoming C) (enc x) u = enc (sourceStep W C b x u) := by
  let b' := fun i => (∑ a, C i a*u a)+b i
  change _ = enc (activate W b' x)
  rw [← physical]
  funext i
  cases i with
  | none => simp [drive,net,bipolar,incoming,Fintype.sum_option]
  | some i =>
    simp only [drive,net,Fintype.sum_option,bipolar,incoming,enc,mul_one,b']
    congr 1
    simp only [mul_assoc, ← Finset.mul_sum]
    ring

theorem all_inputs (W : I → Vec I) (C : I → Vec A) (b x : Vec I) (u : List (Vec A)) :
    u.foldl (drive (bipolar W b) (incoming C)) (enc x) =
      enc (u.foldl (sourceStep W C b) x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a t ih => rw [List.foldl_cons,List.foldl_cons,with_input,ih]

def Aff (f : Vec I → ℚ) : Prop :=
  ∃ w : Vec I, ∃ b : ℚ, ∀ x, f x = (∑ i, w i*x i)+b
theorem fixed (c : ℚ) : Aff (fun _ : Vec I => c) :=
  ⟨fun _ => 0,c,by simp⟩
theorem coord (i : I) : Aff (fun x : Vec I => x i) := by
  classical
  exact ⟨fun j => if i = j then 1 else 0,0,by simp [ite_mul]⟩
variable {f g : Vec I → ℚ}
theorem Aff.add (a : Aff f) (b : Aff g) : Aff (fun x => f x + g x) := by
  obtain ⟨u,c,h⟩ := a
  obtain ⟨v,d,k⟩ := b
  exact ⟨fun i => u i + v i,c+d,fun x => by
    simp only [h,k,add_mul, Finset.sum_add_distrib]; ring⟩
theorem Aff.scale (c : ℚ) (a : Aff f) : Aff (fun x => c*f x) := by
  obtain ⟨u,b,h⟩ := a
  exact ⟨fun i => c*u i,c*b,fun x => by simp only [h,mul_assoc,← Finset.mul_sum,mul_add]⟩
theorem Aff.sub (a : Aff f) (b : Aff g) : Aff (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using a.add (b.scale (-1))
theorem Aff.total [Fintype J] {e : J → Vec I → ℚ} (h : ∀ j, Aff (e j)) :
    Aff (fun x => ∑ j, e j x) := by
  choose w b eq using h
  refine ⟨fun i => ∑ j, w j i, ∑ j, b j,fun x => ?_⟩
  simp only [eq, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
theorem Aff.rewire [Fintype J] (a : Aff f) (p : I → J) :
    Aff (fun x : Vec J => f (fun i => x (p i))) := by
  obtain ⟨u,b,h⟩ := a
  simp only [h]
  exact (Aff.total (e := fun i x => u i*x (p i)) (fun i => (coord (p i)).scale _)).add (fixed b)

structure Layer (I J : Type) [Fintype I] where
  pre : J → Vec I → ℚ
  linear : ∀ j, Aff (pre j)

def Layer.step (d : Layer I J) (x : Vec I) (j : J) := sat (d.pre j x)

theorem Layer.matrix (d : Layer I I) :
    ∃ W : Option I → Vec (Option I), ∀ x, net W (enc x) = enc (d.step x) := by
  choose w b h using d.linear
  refine ⟨bipolar w b, fun x => ?_⟩
  rw [physical]
  have e : activate w b x = d.step x := by funext i;rw [activate,Layer.step,h]
  rw [e]

abbrev Nodes (I J K L : Type) := I ⊕ J ⊕ K ⊕ L
variable [Fintype J] [Fintype K] [Fintype L]
def pipe (a : Layer I J) (b : Layer J K) (c : Layer K L) (d : Layer L I) :
    Layer (Nodes I J K L) (Nodes I J K L) where
  pre
    | .inl i, x => d.pre i (fun l => x (.inr (.inr (.inr l))))
    | .inr (.inl j), x => a.pre j (fun i => x (.inl i))
    | .inr (.inr (.inl k)), x => b.pre k (fun j => x (.inr (.inl j)))
    | .inr (.inr (.inr l)), x => c.pre l (fun k => x (.inr (.inr (.inl k))))
  linear := by
    rintro (i|j|k|l)
    · exact (d.linear i).rewire (J := Nodes I J K L) (fun l => .inr (.inr (.inr l)))
    · exact (a.linear j).rewire (J := Nodes I J K L) Sum.inl
    · exact (b.linear k).rewire (J := Nodes I J K L) (fun j => .inr (.inl j))
    · exact (c.linear l).rewire (J := Nodes I J K L) (fun k => .inr (.inr (.inl k)))

def block (x : Vec (Nodes I J K L)) : Vec I := fun i => x (.inl i)

theorem pipe_four (a : Layer I J) (b : Layer J K) (c : Layer K L) (d : Layer L I)
    (x : Vec (Nodes I J K L)) :
    block (((pipe a b c d).step^[4]) x) = d.step (c.step (b.step (a.step (block x)))) := rfl

end RC.Rational
