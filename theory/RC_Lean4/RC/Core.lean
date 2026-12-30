import Std
/-! Core objects and the ordered observation protocol. -/
set_option autoImplicit false
namespace RC
variable {A Y S : Type}
structure Machine (A Y S : Type) where
  step : S → A → S
  out : S → Y
  root : S

def run (δ : S → A → S) (s : S) : List A → S
  | [] => s
  | a :: w => run δ (δ s a) w

@[simp] theorem run_nil (δ : S → A → S) (s : S) : run δ s [] = s := rfl
@[simp] theorem run_cons (δ : S → A → S) (s : S) (a : A) (u : List A) :
    run δ s (a :: u) = run δ (δ s a) u := rfl

theorem run_append (δ : S → A → S) (s : S) (u v : List A) :
    run δ s (u ++ v) = run δ (run δ s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (δ s a)

def Machine.resp (M : Machine A Y S) (s : S) (w : List A) : Y :=
  M.out (run M.step s w)
def Machine.eval (M : Machine A Y S) (w : List A) : Y :=
  M.resp M.root w

structure WordOrder (A : Type) where
  lt : List A → List A → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  total : ∀ x y, lt x y ∨ x = y ∨ lt y x
  append_left : ∀ {x y}, lt x y → ∀ z, lt (z++x) (z++y)
  append_right : ∀ {x y}, lt x y → ∀ z, lt (x++z) (y++z)
  short : ∀ {x y : List A}, x.length < y.length → lt x y
  wf : WellFounded lt

end RC
