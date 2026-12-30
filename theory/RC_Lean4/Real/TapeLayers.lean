import TapeCode

/-! A table of finite-control actions compiles to four rational affine layers.
One layer extracts two adjacent thresholds for every possible top symbol.
A second evaluates all branches and selects exactly one. The third masks the
bounded values. The fourth sums. All data paths are synchronous. -/
set_option autoImplicit false
namespace RC.TapeLayers
open Turing RC.Rational RC.TapeCode
abbrev State (Q : Type) (m : ℕ) := Q × Sym m
abbrev Cell (Q : Type) (m : ℕ) := (State Q m) ⊕ Bool
abbrev Rule (Q : Type) (m : ℕ) := State Q m × Sym m × Sym m
abbrev LayerOne (Q : Type) (m : ℕ) := Cell Q m ⊕ Bool × Sym m × Bool
abbrev LayerTwo (Q : Type) (m : ℕ) := Rule Q m × Option (Cell Q m)
abbrev LayerThree (Q : Type) (m : ℕ) := Rule Q m × Cell Q m
abbrev Circuit (Q : Type) (m : ℕ) :=
  Nodes (Cell Q m) (LayerOne Q m) (LayerTwo Q m) (LayerThree Q m)
abbrev Conf (Q : Type) (m : ℕ) := TM0.Cfg (Sym m) Q
variable {Q : Type} {m : ℕ} [DecidableEq Q]

def key (c : Conf Q m) : Rule Q m :=
  ((c.q,c.Tape.head),c.Tape.left.head,c.Tape.right.head)
def side (c : Conf Q m) (d : Bool) :=
  if d then c.Tape.right else c.Tape.left
def hot (p s : State Q m) : ℚ := if p = s then 1 else 0
def view (c : Conf Q m) : Vec (Cell Q m)
  | .inl p => hot p (key c).1
  | .inr d => code (side c d)

theorem bounded (c : Conf Q m) (i : Cell Q m) : 0 ≤ view c i ∧ view c i ≤ 1 := by
  cases i with
  | inl p => simp only [view,hot]; split <;> norm_num
  | inr d => exact box _

variable [Inhabited Q] (M : TM0.Machine (Sym m) Q)

def tick (c : Conf Q m) : Conf Q m := (TM0.step M c).getD c

def dest (r : Rule Q m) : State Q m :=
  match M r.1.1 r.1.2 with
  | none => r.1
  | some (q,.write a) => (q,a)
  | some (q,.move .left) => (q,r.2.1)
  | some (q,.move .right) => (q,r.2.2)

def act (r : Rule Q m) (i : Cell Q m) (x : Vec (Cell Q m)) : ℚ :=
  match i with
  | .inl p => hot p (dest M r)
  | .inr d =>
    let z := x (.inr d)
    match M r.1.1 r.1.2 with
    | some (_,.move .left) =>
      if d then (digit r.1.2 + z) / radix m else radix m*z - digit r.2.1
    | some (_,.move .right) =>
      if d then radix m*z - digit r.2.2 else (digit r.1.2 + z) / radix m
    | _ => z

theorem actual (c : Conf Q m) (i : Cell Q m) :
    act M (key c) i (view c) = view (tick M c) i := by
  rcases c with ⟨q,⟨a,l,r⟩⟩
  rcases hi : M q a with _ | ⟨q',s⟩
  · cases i <;> simp [act,key,dest,tick,TM0.step,view,side,hi]
  cases s with
  | write b => cases i <;> simp [act,key,dest,tick,TM0.step,view,side,hi,Tape.write]
  | move d =>
    rcases i with p|(_|_)
    · cases d <;> simp [act,key,dest,tick,TM0.step,view,side,hi,Tape.move]
    · cases d <;> simp [act,key,dest,tick,TM0.step,view,side,hi,Tape.move,cons,pop]
    · cases d <;> simp [act,key,dest,tick,TM0.step,view,side,hi,Tape.move,cons,pop]

variable [Fintype Q]

theorem act_linear (r : Rule Q m) (i : Cell Q m) : Aff (act M r i) := by
  cases i with
  | inl p => exact fixed _
  | inr d =>
    have v := coord (I := Cell Q m) (.inr d)
    have push : Aff (fun x : Vec (Cell Q m) => (digit r.1.2 + x (.inr d))/radix m) := by
      simp only [div_eq_inv_mul]
      exact ((fixed _).add v).scale _
    have pull (a : Sym m) := (v.scale (radix m)).sub (fixed (digit a))
    unfold act
    simp only
    cases M r.1.1 r.1.2 with
    | none => exact v
    | some v' =>
      rcases v' with ⟨q,s⟩
      cases s with
      | write => exact v
      | move dir =>
        cases dir <;> cases d <;> first | exact push | exact pull _

def first : Layer (Cell Q m) (LayerOne Q m) where
  pre
    | .inl i, x => x i
    | .inr (d,a,k), x => radix m * x (.inr d) - digit a + (if k then -1 else 1)
  linear := by
    rintro (i|⟨d,a,k⟩)
    · exact coord i
    · exact (((coord (I := Cell Q m) (.inr d)).scale (radix m)).sub
        (fixed (digit a))).add (fixed (if k then -1 else 1))

def retained (x : Vec (LayerOne Q m)) : Vec (Cell Q m) := fun i => x (.inl i)
def detect (d : Bool) (a : Sym m) (x : Vec (LayerOne Q m)) :=
  x (.inr (d,a,false)) - x (.inr (d,a,true))
def checkRule (r : Rule Q m) (x : Vec (LayerOne Q m)) :=
  x (.inl (.inl r.1)) + detect false r.2.1 x + detect true r.2.2 x - 2

omit [Inhabited Q] in
theorem retain (c : Conf Q m) : retained (first.step (view c)) = view c := by
  funext i
  exact sat_id (bounded c i)

omit [Inhabited Q] in
theorem detect_top (c : Conf Q m) (d : Bool) (a : Sym m) :
    detect d a (first.step (view c)) =
      if a = (side c d).head then 1 else 0 := read_digit _ _

omit [Inhabited Q] in
theorem exactly_one (c : Conf Q m) (r : Rule Q m) :
    sat (checkRule r (first.step (view c))) = if r = key c then 1 else 0 := by
  have h : first.step (view c) (.inl (.inl r.1)) = hot r.1 (key c).1 :=
    congrFun (retain c) (.inl r.1)
  rw [checkRule,h,detect_top,detect_top]
  rcases r with ⟨p,l,u⟩
  simp only [key,hot,side,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq]
  by_cases a : p = (c.q,c.Tape.head) <;> by_cases b : l = c.Tape.left.head <;>
    by_cases e : u = c.Tape.right.head <;> norm_num [a,b,e,sat]

def second : Layer (LayerOne Q m) (LayerTwo Q m) where
  pre
    | (r,none), x => checkRule r x
    | (r,some i), x => act M r i (retained x)
  linear := by
    have e (d) (a : Sym m) : Aff (detect (Q := Q) d a) :=
      (coord (I := LayerOne Q m) (.inr (d,a,false))).sub (coord (I := LayerOne Q m) (.inr (d,a,true)))
    rintro ⟨r,_|i⟩
    · exact (((coord (I := LayerOne Q m) (.inl (.inl r.1))).add
        (e false r.2.1)).add (e true r.2.2)).sub (fixed 2)
    · exact (act_linear M r i).rewire (J := LayerOne Q m) Sum.inl

def third : Layer (LayerTwo Q m) (LayerThree Q m) where
  pre p x := x (p.1,some p.2) + x (p.1,none) - 1
  linear p := ((coord (p.1,some p.2)).add (coord (p.1,none))).sub (fixed 1)

def fourth : Layer (LayerThree Q m) (Cell Q m) where
  pre i x := ∑ r : Rule Q m, x (r,i)
  linear i := Aff.total (e := fun r x => x (r,i)) (fun r => coord (r,i))

theorem mask (c : Conf Q m) (r : Rule Q m) (i : Cell Q m) :
    third.step ((second M).step (first.step (view c))) (r,i) =
      if r = key c then view (tick M c) i else 0 := by
  change sat (sat (act M r i (retained (first.step (view c)))) +
    sat (checkRule r (first.step (view c))) - 1) = _
  rw [retain,exactly_one]
  by_cases e : r = key c
  · rw [if_pos e,if_pos e,e,actual,add_sub_cancel_right,sat_id (bounded _ _),
      sat_id (bounded _ _)]
  · rw [if_neg e,if_neg e,add_zero]
    exact sat_bot (sub_nonpos.mpr (sat_box _).2)

def wiring : Layer (Circuit Q m) (Circuit Q m) := pipe first (second M) third fourth

theorem four (c : Conf Q m) (x : Vec (Circuit Q m)) (hx : block x = view c) :
    block (((wiring M).step^[4]) x) = view (tick M c) := by
  rw [wiring,pipe_four,hx]
  funext i
  change sat (∑ r : Rule Q m, third.step ((second M).step (first.step (view c))) (r,i)) = _
  simp only [mask,Finset.sum_ite_eq', Finset.mem_univ,↓reduceIte]
  exact sat_id (bounded _ _)

end RC.TapeLayers
