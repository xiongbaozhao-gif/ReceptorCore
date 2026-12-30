import Effective

/-! One code-valued primitive recursive function of BOTH input and time.
The denominator is stored minus one, hence all codes decode. -/
set_option autoImplicit false
namespace RC.Effective
open RC.Rational
abbrev Triple := ℕ × ℕ × ℕ
def unpack (c : Triple) : ℚ := ((c.1 : ℚ) - c.2.1) / (c.2.2.succ : ℚ)
variable {X Y : Type} [Primcodable X] [Primcodable Y] {n : ℕ}

theorem Represents.comp {a : X → ℚ} (ha : Represents a)
    {f : Y → X} (h : Primrec f) : Represents (fun y => a (f y)) := by
  obtain ⟨_,_,_,hp,hq,hr,e⟩ := ha
  exact ⟨_,_,_,hp.comp h,hq.comp h,hr.comp h,fun y => e (f y)⟩

theorem decoded {c : X → Triple} (h : Primrec c) :
    Represents (fun x => unpack (c x)) :=
  ⟨_,_,_,Primrec.fst.comp h,Primrec.fst.comp (Primrec.snd.comp h),
    Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp h)),fun _ => ⟨Nat.succ_pos _,rfl⟩⟩

theorem assemble (v : X → Vec (Fin n)) (hv : ∀ i, Represents (fun x => v x i)) :
    ∃ c : X → Fin n → Triple, Primrec c ∧ ∀ x, (fun i => unpack (c x i)) = v x := by
  have piece (i : Fin n) : ∃ c : X → Triple, Primrec c ∧ ∀ x, unpack (c x) = v x i := by
    obtain ⟨a,b,d,ha,hb,hd,eq⟩ := hv i
    refine ⟨_,ha.pair (hb.pair (Primrec.pred.comp hd)),fun x => ?_⟩
    change ((a x : ℚ) - b x) / ((d x).pred.succ : ℚ) = v x i
    rw [Nat.succ_pred_eq_of_pos (eq x).1]
    exact (eq x).2.symm
  choose c hc e using piece
  exact ⟨fun x i => c i x,Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr hc).swap,
    fun x => funext (fun i => e i x)⟩

variable {A : Type} [Fintype A]
variable (W : Fin n → Vec (Fin n)) (E : Fin n → Vec A) (B : A → Fin n → Vec (Fin n))

theorem uniform_time (h : X → Vec (Fin n)) (u : ℕ → X → Vec A)
    (hh : ∀ i, Represents (fun x => h x i))
    (hu : ∀ a, Represents (fun p : X × ℕ => u p.2 p.1 a)) :
    ∃ c : X → ℕ → Fin n → Triple, Primrec₂ c ∧
      ∀ x t, (fun i => unpack (c x t i)) = run W E B h u t x := by
  obtain ⟨init,hi,ei⟩ := assemble h hh
  let Z := X × ℕ × (Fin n → Triple)
  let state : Z → Vec (Fin n) := fun p i => unpack (p.2.2 i)
  let input : Z → Vec A := fun p => u p.2.1 p.1
  have hs (i : Fin n) : Represents (fun p => state p i) :=
    decoded (Primrec.fin_app.comp (Primrec.snd.comp Primrec.snd) (Primrec.const i))
  have hx (a : A) : Represents (fun p => input p a) :=
    (hu a).comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
  obtain ⟨next,hn,en⟩ := assemble (fun p => advance W E B (state p) (input p))
    (full_step W E B state input hs hx)
  let c (x : X) (t : ℕ) := t.rec (motive := fun _ => Fin n → Triple)
    (init x) (fun k v => next (x,k,v))
  refine ⟨c,Primrec.nat_rec hi hn.to₂,fun x t => ?_⟩
  induction t with
  | zero => exact ei x
  | succ t ih =>
    change (fun i => unpack (next (x,t,c x t) i)) = _
    rw [en (x,t,c x t)]
    change advance W E B (fun i => unpack (c x t i)) (u t x) = _
    rw [ih,run]

theorem uniform_threshold (h : X → Vec (Fin n)) (u : ℕ → X → Vec A)
    (hh : ∀ i, Represents (fun x => h x i))
    (hu : ∀ a, Represents (fun p : X × ℕ => u p.2 p.1 a))
    (Q : Fin n → Vec (Fin n)) (μ : Vec (Fin n)) (ρ : ℚ) :
    PrimrecPred (fun p : X × ℕ =>
      let v := run W E B h u p.2 p.1
      (∑ i, ∑ j, Q i j * (v i - μ i) * (v j - μ j)) ≤ ρ) := by
  obtain ⟨c,hc,e⟩ := uniform_time W E B h u hh hu
  have he (i : Fin n) : Represents (fun p : X × ℕ => run W E B h u p.2 p.1 i - μ i) := by
    have val : Represents (fun p : X × ℕ => unpack (c p.1 p.2 i)) :=
      decoded (Primrec.fin_app.comp (hc.comp Primrec.fst Primrec.snd) (Primrec.const i))
    have heq : (fun p : X × ℕ => run W E B h u p.2 p.1 i - μ i) =
        (fun p : X × ℕ => unpack (c p.1 p.2 i) + -μ i) := by
      funext p
      rw [← e p.1 p.2,sub_eq_add_neg]
    rw [heq]
    exact val.add (constant _)
  exact rational_threshold _ he Q ρ

end RC.Effective
