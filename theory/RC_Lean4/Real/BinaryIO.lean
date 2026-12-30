import Universal

/-! Input, output and divergence in Theorem 4.8. Unlike a specification in
terms of decoded tape equality, capture below actually reads the rational
registers and returns an optional code. The decoder has a finite budget. -/
set_option autoImplicit false
namespace RC.BinaryIO
open Turing RC.TapeCode RC.Rational RC.TapeLayers RC.Universal

variable {m : ℕ}
def letter (m : ℕ) (b : Bool) : Sym (m+2) := ⟨if b then 2 else 1,by split <;> omega⟩
def tape (m : ℕ) (w : List Bool) := ListBlank.mk (w.map (letter m))
def decode (m : ℕ) (x : ℚ) : ℕ → Option (List Bool)
  | 0 => if x = 0 then some [] else none
  | n+1 =>
    if x = 0 then some []
    else if top (m+2) x = letter m false then
      (decode m (popDigit (m+2) x) n).map (false :: ·)
    else if top (m+2) x = letter m true then
      (decode m (popDigit (m+2) x) n).map (true :: ·)
    else none

theorem nonempty_code (b : Bool) (w : List Bool) :
    code (tape m (b :: w)) ≠ 0 := by
  have e : tape m (b :: w) = (tape m w).cons (letter m b) := rfl
  have h : 0 < digit (letter m b) := by cases b <;> norm_num [digit,letter]
  rw [e,cons]
  exact (div_pos (add_pos_of_pos_of_nonneg h (box _).1) (radix_pos _)).ne'

theorem decoding (m : ℕ) (w : List Bool) (n : ℕ) (h : w.length ≤ n) :
    decode m (code (tape m w)) n = some w := by
  induction w generalizing n with
  | nil =>
    have e : code (tape m []) = 0 := rfl
    cases n <;> rw [decode,if_pos e]
  | cons b w ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have t : (tape m (b :: w)).head = letter m b := rfl
      have l : (tape m (b :: w)).tail = tape m w := rfl
      have e : popDigit (m+2) (code (tape m (b::w))) = code (tape m w) := by
        rw [popDigit,correct_top,pop,l]
      rw [decode,if_neg (nonempty_code _ _),correct_top,t,e,ih n (Nat.le_of_succ_le_succ h)]
      cases b
      · simp
      · have ne : letter m true ≠ letter m false := by
          intro f
          have := congrArg Fin.val f
          simp [letter] at this
        simp [ne]

theorem distinct (m : ℕ) : Function.Injective (fun w => code (tape m w)) := by
  intro w v h
  have a := decoding m w (w.length + v.length) (by omega)
  change code (tape m w) = code (tape m v) at h
  rw [h,decoding m v _ (by omega)] at a
  exact (Option.some.inj a).symm

variable {Q : Type} [Inhabited Q] [DecidableEq Q] [Fintype Q]

def enabled (M : TM0.Machine (Sym m) Q) (y : RCState Q m) :=
  (Finset.univ : Finset (State Q m)).filter (fun p =>
    (y (reg (.inl p))-1)^2 ≤ 1 ∧ (M p.1 p.2).isNone = true)

def capture (M : TM0.Machine (Sym m) Q) (y : RCState Q m) : Option ℚ :=
  if (enabled M y).Nonempty then some (∑ p ∈ enabled M y, outCode y p) else none

theorem aligned (M : TM0.Machine (Sym m) Q) (y : RCState Q m) (c : Conf Q m)
    (h : read y = view c) :
    capture M y = if (TM0.step M c).isNone then some (code c.Tape.right₀) else none := by
  have eq : enabled M y = if (TM0.step M c).isNone then {(key c).1} else ∅ := by
    ext p
    simp only [enabled,Finset.mem_filter,Finset.mem_univ,true_and]
    change fires y p ∧ _ ↔ _
    rw [fires_iff c y h]
    have t : (TM0.step M c).isNone = (M (key c).1.1 (key c).1.2).isNone := by
      cases c; simp [TM0.step,key]
    rw [t]
    split <;> simp_all
  rw [capture,eq]
  split <;> simp [out_exact c y h]

theorem machine (M : TM0.Machine (Sym m) Q) :
    ∃ W : Weights Q m, ∀ (w : List (Sym m)) (z : ℚ),
      (∃ n : ℕ, capture M ((net W)^[4*n] (load w)) = some z) ↔
      ∃ t ∈ TM0.eval M w, code t = z := by
  obtain ⟨W,sim⟩ := RC.Universal.compile M
  refine ⟨W,fun w z => ?_⟩
  constructor
  · rintro ⟨n,h⟩
    have hc := aligned M _ _ (sim (TM0.init w) n)
    unfold load at h
    rw [hc] at h
    split at h
    · rename_i e
      exact ⟨_,Part.mem_map _ (Turing.mem_eval.mpr
        ⟨(reach_iff M _ _).mpr ⟨n,rfl⟩,Option.isNone_iff_eq_none.mp e⟩),Option.some.inj h⟩
    · contradiction
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨c,he,rfl⟩ := (Part.mem_map_iff _).mp ht
    obtain ⟨hr,hf⟩ := Turing.mem_eval.mp he
    obtain ⟨n,e⟩ := (reach_iff M _ _).mp hr
    refine ⟨n,?_⟩
    unfold load
    rw [aligned M _ _ (sim (TM0.init w) n),e,hf]
    rfl

/-- The exact partial binary-string graph for an arbitrary finite program.
No maximum input length, tape length or halting time is fixed. -/
theorem binary_graph (M : TM0.Machine (Sym (m+2)) Q) :
    ∃ W : Weights Q (m+2), ∀ u v : List Bool,
      tape m v ∈ TM0.eval M (u.map (letter m)) ↔
      ∃ n : ℕ, capture M ((net W)^[4*n] (load (u.map (letter m)))) = some (code (tape m v)) := by
  obtain ⟨W,eq⟩ := machine M
  refine ⟨W,fun u v => ?_⟩
  rw [eq]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨t,h,e⟩ => injective e ▸ h⟩

theorem nonhalting (M : TM0.Machine (Sym m) Q) :
    ∃ W : Weights Q m, ∀ w : List (Sym m),
      (¬ (TM0.eval M w).Dom) ↔
        ∀ n : ℕ, capture M ((net W)^[4*n] (load w)) = none := by
  obtain ⟨W,eq⟩ := machine M
  refine ⟨W,fun w => ⟨?_,?_⟩⟩
  · intro h n
    cases e : capture M ((net W)^[4*n] (load w)) with
    | none => rfl
    | some z =>
      obtain ⟨_,⟨d,_⟩,_⟩ := (eq w z).mp ⟨n,e⟩
      exact (h d).elim
  · intro h hd
    obtain ⟨n,hn⟩ := (eq w _).mpr ⟨_,⟨hd,rfl⟩,rfl⟩
    rw [h] at hn
    contradiction
end RC.BinaryIO
