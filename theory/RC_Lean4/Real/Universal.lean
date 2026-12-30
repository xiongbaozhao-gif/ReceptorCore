import TapeLayers
/-! Theorem 4.8. Direct simulation of mathlib's Post-Turing TM0. No result on
universal neural nets is an axiom or a hypothesis. Registers are sampled on
ticks 4n, including tick zero. A final right half-tape uses TM0's own quotient
convention. A finite tape is supplied to the input encoder independent of M. -/
set_option autoImplicit false
namespace RC.Universal
open Turing RC.TapeCode RC.Rational RC.TapeLayers
variable {Q : Type} {m : ℕ}
abbrev Idx (Q : Type) (m : ℕ) := Option (Circuit Q m)
abbrev RCState (Q : Type) (m : ℕ) := Vec (Idx Q m)
abbrev Weights (Q : Type) (m : ℕ) := Idx Q m → RCState Q m

def reg (i : Cell Q m) : Idx Q m := some (.inl i)
def read (y : RCState Q m) (i : Cell Q m) := (y (reg i)+1)/2

theorem read_enc (x : Vec (Circuit Q m)) : read (enc x) = block x := by
  funext i
  simp only [read,reg,enc,block]
  ring

/-- A rational test for the first digit. It does not use a tape oracle. -/
def candidates (m : ℕ) (x : ℚ) :=
  (Finset.univ : Finset (Sym m)).filter (fun a => test a x false - test a x true = 1)
def top (m : ℕ) (x : ℚ) : Sym m := 
  let v := ∑ a ∈ candidates m x, a.val
  if h : v < m+1 then ⟨v,h⟩ else 0
theorem correct_top (l : ListBlank (Sym m)) : top m (code l) = l.head := by
  have one : candidates m (code l) = {l.head} := by
    ext i
    simp only [candidates,Finset.mem_filter,Finset.mem_univ,true_and,read_digit,
      Finset.mem_singleton]
    split <;> simp_all
  simp [top,one,l.head.isLt]

def popDigit (m : ℕ) (x : ℚ) := radix m * x - digit (top m x)
def remainder (m : ℕ) (x : ℚ) (n : ℕ) := ((popDigit m)^[n]) x
theorem rest_code (l : ListBlank (Sym m)) (n : ℕ) :
    remainder m (code l) n = code ((ListBlank.tail^[n]) l) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold remainder at *
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',popDigit,correct_top,pop]

theorem read_nth (l : ListBlank (Sym m)) (n : ℕ) :
    top m (remainder m (code l) n) = l.nth n := by
  rw [rest_code,correct_top]
  induction n generalizing l with
  | zero => exact (ListBlank.nth_zero _).symm
  | succ n ih => rw [Function.iterate_succ_apply,ih,ListBlank.nth_succ]

theorem output_finite (l : ListBlank (Sym m)) : ∃ n, remainder m (code l) n = 0 := by
  induction l using ListBlank.induction_on with
  | _ t =>
    induction t with
    | nil => exact ⟨0,rfl⟩
    | cons a t ih =>
      obtain ⟨n,h⟩ := ih
      refine ⟨n+1,?_⟩
      unfold remainder at *
      rw [Function.iterate_succ_apply,popDigit,correct_top,pop,ListBlank.tail_mk]
      exact h

variable [DecidableEq Q]

def start (c : Conf Q m) : Vec (Circuit Q m)
  | .inl i => view c i
  | .inr _ => 0

theorem initial_bound (c : Conf Q m) (i : Idx Q m) :
    -1 ≤ enc (start c) i ∧ enc (start c) i ≤ 1 := by
  rcases i with _|⟨j|j⟩
  · norm_num [enc]
  · simp only [enc,start]
    constructor <;> linarith [(bounded c j).1,(bounded c j).2]
  · norm_num [enc,start]

/-- A unit-scale Gaussian group on each control coordinate, with center
+1 and squared-distance threshold 1. All inactive coordinates have distance 4. -/
def fires (x : RCState Q m) (p : State Q m) : Prop :=
  (x (reg (.inl p)) - 1)^2 ≤ 1

theorem fires_iff (c : Conf Q m) (y : RCState Q m) (h : read y = view c) (p : State Q m) :
    fires y p ↔ p = (key c).1 := by
  have e := congrFun h (.inl p)
  simp only [read,view,hot] at e
  unfold fires
  by_cases hp : p = (key c).1
  · rw [if_pos hp] at e
    have he : y (reg (.inl p)) = 1 := by linarith
    rw [he]; norm_num [hp]
  · rw [if_neg hp] at e
    have he : y (reg (.inl p)) = -1 := by linarith
    rw [he]; norm_num [hp]

def outCode (y : RCState Q m) (p : State Q m) :=
  (digit p.2 + read y (.inr true)) / radix m

theorem out_exact (c : Conf Q m) (y : RCState Q m) (h : read y = view c) :
    outCode y (key c).1 = code c.Tape.right₀ := by
  rw [outCode,h,Tape.right₀,cons]
  rfl

variable [Inhabited Q] (M : TM0.Machine (Sym m) Q)

/-- Only test the finite halting table and the recorded output code. -/
def finish (y : RCState Q m) (z : ℚ) : Prop :=
  ∃ p : State Q m, fires y p ∧ M p.1 p.2 = none ∧ outCode y p = z

theorem terminal (c : Conf Q m) (y : RCState Q m) (h : read y = view c)
    (l : ListBlank (Sym m)) :
    finish M y (code l) ↔ TM0.step M c = none ∧ c.Tape.right₀ = l := by
  have t : TM0.step M c = none ↔ M (key c).1.1 (key c).1.2 = none := by
    cases c; simp [TM0.step,key]
  rw [t]
  constructor
  · rintro ⟨p,hp,halt,result⟩
    rw [(fires_iff c y h p).mp hp] at halt result
    rw [out_exact c y h] at result
    exact ⟨halt,injective result⟩
  · rintro ⟨halt,rfl⟩
    exact ⟨_, (fires_iff c y h _).mpr rfl,halt,out_exact c y h⟩

omit [DecidableEq Q] in
theorem reach_iff (c d : Conf Q m) :
    Turing.Reaches (TM0.step M) c d ↔ ∃ n : ℕ, (tick M)^[n] c = d := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | @tail x y _ e ih =>
      obtain ⟨n,rfl⟩ := ih
      refine ⟨n+1,?_⟩
      change TM0.step M _ = some y at e
      rw [Function.iterate_succ_apply']
      exact (congrArg (fun t : Option (Conf Q m) => t.getD _) e)
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => exact .refl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      generalize hx : (tick M)^[n] c = x at *
      change Turing.Reaches _ _ ((TM0.step M x).getD x)
      cases he : TM0.step M x with
      | none => exact ih
      | some y => exact Relation.ReflTransGen.tail ih (show TM0.step M x = some y from he)

variable [Fintype Q]

def load (w : List (Sym m)) : RCState Q m := enc (start (TM0.init w : Conf Q m))

theorem compile :
    ∃ W : Weights Q m, ∀ (c : Conf Q m) (n : ℕ),
      read ((net W)^[4*n] (enc (start c))) = view ((tick M)^[n] c) := by
  obtain ⟨W,hW⟩ := (wiring M).matrix
  refine ⟨W,fun c n => ?_⟩
  have all (x : Vec (Circuit Q m)) (k : ℕ) :
      (net W)^[k] (enc x) = enc (((wiring M).step^[k]) x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,hW,Function.iterate_succ_apply']
  rw [all,read_enc]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (4*n) 4,Function.iterate_add_apply,Function.iterate_succ_apply' (tick M)]
    exact four M _ _ ih

/-- Every finite TM0 program has one fixed matrix. Both directions of partial
semantics, including divergence and a halt at the initial configuration. -/
theorem theorem_4_8 :
    ∃ W : Weights Q m, ∀ (w : List (Sym m)) (l : ListBlank (Sym m)),
       l ∈ TM0.eval M w ↔
       ∃ n : ℕ, finish M ((net W)^[4*n] (load w)) (code l) := by
  obtain ⟨W,step⟩ := compile M
  refine ⟨W,fun w l => ?_⟩
  rw [TM0.eval,Part.mem_map_iff]
  constructor
  · rintro ⟨c,hc,out⟩
    obtain ⟨path,halt⟩ := Turing.mem_eval.mp hc
    obtain ⟨n,he⟩ := (reach_iff M _ _).mp path
    refine ⟨n,(terminal M _ _ (step (TM0.init w) n) l).mpr ?_⟩
    rw [he]; exact ⟨halt,out⟩
  · rintro ⟨n,h⟩
    obtain ⟨halt,out⟩ := (terminal M _ _ (step (TM0.init w) n) l).mp h
    exact ⟨_,Turing.mem_eval.mpr ⟨(reach_iff M _ _).mpr ⟨n,rfl⟩,halt⟩,out⟩

end RC.Universal
