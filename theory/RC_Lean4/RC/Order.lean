import RC.Core
set_option autoImplicit false
namespace RC
variable {A : Type}

/-- A finite alphabet numbered from zero. Only the alphabet, never the teacher, is enumerated. -/
structure Alphabet (A : Type) where
  letters : List A
  complete : ∀ a, a ∈ letters
  unique : letters.Nodup
  pos : letters.length > 0
  digit : A → Nat
  bound : ∀ a, digit a < letters.length
  inj : ∀ {a b}, digit a = digit b → a = b

namespace Alphabet
def num (m : Nat) (hp : 0 < m) : Alphabet (Fin m) where
  letters := List.finRange m
  complete := by intro a; exact List.mem_iff_getElem.mpr ⟨a.val,by simp,by simp⟩
  unique := by rw [List.Nodup,List.pairwise_iff_getElem]; intro i j hi hj lt; simp [Fin.ext_iff, Nat.ne_of_lt lt]
  pos := by simpa
  digit := Fin.val
  bound := by intro a; simp
  inj := by intro a b; exact Fin.ext

variable (C : Alphabet A)
abbrev size := C.letters.length

def code : List A → Nat
 | [] => 0
 | a :: t => (C.digit a + 1) * C.size ^ t.length + code t

def beginAt : Nat → Nat
 | 0 => 0
 | n+1 => C.size ^ n + beginAt n

theorem bounds (w : List A) :
    C.beginAt w.length ≤ C.code w ∧ C.code w < C.beginAt (w.length+1) := by
  induction w with
  | nil => simp [beginAt, code]
  | cons a w ih =>
    have hp := Nat.pow_pos (n := w.length) C.pos
    have hd := C.bound a
    have hu := Nat.mul_le_mul_right (C.size ^ w.length) (show C.digit a + 1 ≤ C.size from hd)
    have hl := Nat.mul_le_mul_right (C.size ^ w.length) (show 1 ≤ C.digit a + 1 by omega)
    rw [Nat.one_mul] at hl
    rw [Nat.mul_comm C.size] at hu
    change C.beginAt (w.length+1) ≤ (C.digit a+1)*C.size^w.length + C.code w ∧
      (C.digit a+1)*C.size^w.length + C.code w < C.beginAt (w.length+1+1)
    rw [show C.beginAt (w.length+1+1) = C.size ^ (w.length+1) + C.beginAt (w.length+1) from rfl, Nat.pow_succ]
    have hb : C.beginAt (w.length+1) = C.size ^ w.length + C.beginAt w.length := rfl
    omega

theorem begin_mono {n k : Nat} (h : n ≤ k) : C.beginAt n ≤ C.beginAt k := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k h ih => rw [beginAt]; omega

theorem length_bound (w : List A) : w.length ≤ C.code w := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have h := Nat.mul_pos (Nat.succ_pos (C.digit a)) (Nat.pow_pos (n:=t.length) C.pos)
    change 0 < (C.digit a + 1) * C.size ^ t.length at h
    rw [List.length_cons,code]
    omega

theorem short {x y : List A} (h : x.length < y.length) : C.code x < C.code y :=
  Nat.lt_of_lt_of_le (C.bounds x).2 (Nat.le_trans (C.begin_mono h) (C.bounds y).1)

theorem cons_lt {a b : A} {x y : List A} (l : x.length = y.length)
    (h : C.digit a < C.digit b) : C.code (a::x) < C.code (b::y) := by
  have h1 := (C.bounds x).2
  have h2 := (C.bounds y).1
  have h3 := Nat.mul_le_mul_right (C.size ^ y.length)
    (show C.digit a + 1 + 1 ≤ C.digit b + 1 by omega)
  rw [Nat.add_mul, Nat.one_mul] at h3
  rw [beginAt, l] at h1
  rw [code, code, l]
  omega

theorem len_le {x y : List A} (h : C.code x ≤ C.code y) : x.length ≤ y.length :=
  Nat.le_of_not_gt (fun h' => Nat.not_lt_of_le h (C.short h'))

theorem code_inj {x y : List A} (h : C.code x = C.code y) : x = y := by
  have l := Nat.le_antisymm (C.len_le (Nat.le_of_eq h)) (C.len_le (Nat.le_of_eq h.symm))
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at l
    | cons b y =>
      simp only [List.length_cons, Nat.succ.injEq] at l
      have hn := fun (ha : C.digit a < C.digit b) => (Nat.ne_of_lt (C.cons_lt l ha)) h
      have hm := fun (hb : C.digit b < C.digit a) => (Nat.ne_of_lt (C.cons_lt l.symm hb)) h.symm
      have e : a = b := C.inj (Nat.le_antisymm (Nat.le_of_not_gt hm) (Nat.le_of_not_gt hn))
      subst b
      rw [code, code, l] at h
      exact congrArg (List.cons a) (ih (Nat.add_left_cancel h) l)

theorem app (x y : List A) :
    C.code (x ++ y) = C.code x * C.size ^ y.length + C.code y := by
  induction x with
  | nil => simp [code]
  | cons a x ih =>
    simp only [List.cons_append, code, List.length_append, ih, Nat.pow_add, Nat.add_mul,
      Nat.mul_assoc, Nat.add_assoc]

theorem left {x y : List A} (h : C.code x < C.code y) (z : List A) :
    C.code (z ++ x) < C.code (z ++ y) := by
  rw [app,app]
  exact Nat.add_lt_add_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.pos (C.len_le (Nat.le_of_lt h)))) h

theorem right {x y : List A} (h : C.code x < C.code y) (z : List A) :
    C.code (x ++ z) < C.code (y ++ z) := by
  rw [app,app]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos C.pos)) _

def order : WordOrder A where
  lt x y := C.code x < C.code y
  irrefl _ := Nat.lt_irrefl _
  trans := Nat.lt_trans
  total x y := (Nat.lt_trichotomy (C.code x) (C.code y)).imp_right
    (fun a => a.imp_left C.code_inj)
  append_left := C.left
  append_right := C.right
  short := C.short
  wf := (measure C.code).wf

end Alphabet
end RC
