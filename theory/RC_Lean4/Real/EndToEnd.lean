import RC.Deployment
import RC.Snapshot
import Bridge
import Protocol

/-!
End-to-end certification at a fixed *committed* training stage. In the online
driver n counts updates after the empty word, so the paper's j equals n+1.
There is a common encoded start state for each evaluated word. Stop is an
ordinary output label; none denotes silence. No input reset is inferred for
a separate, continuously running deployment.
-/
set_option autoImplicit false
noncomputable section
namespace RC.EndToEnd
open RC.Online RC.RealGaussian
variable {A S Y : Type}

/-- A maximizing readout exists. This includes the case of no eligible group. -/
theorem valid_exists [Fintype Y] (q ρ s : Y → ℝ) :
    ∃ a : Option Y, Protocol.Valid q ρ s a := by
  classical
  let T := Finset.univ.filter fun c => q c ≤ ρ c
  by_cases h : T.Nonempty
  · obtain ⟨y, hy, win⟩ := Finset.exists_max_image T s h
    exact ⟨some y, (Finset.mem_filter.mp hy).2,
      fun c hc => win c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)⟩
  · refine ⟨none, ?_⟩
    intro c
    exact lt_of_not_ge fun hc => h ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩

/-- The particular tie convention is immaterial below: we also prove uniqueness
for every selector satisfying Protocol.Valid. -/
def select [Fintype Y] (q ρ s : Y → ℝ) : Option Y :=
  Classical.choose (valid_exists q ρ s)

theorem select_valid [Fintype Y] (q ρ s : Y → ℝ) :
    Protocol.Valid q ρ s (select q ρ s) := Classical.choose_spec (valid_exists q ρ s)

def score (q : Y → ℝ) (κ : ℝ) (y : Y) := -q y / 2 + κ

/-- Exact logical meaning of the competition, including a designated stop label. -/
structure Accepted [Fintype Y] (q ρ s : Y → ℝ) (y : Y) : Prop where
  strict : Protocol.Strict q ρ s (some y)
  valid_iff : ∀ a, Protocol.Valid q ρ s a ↔ a = some y
  selected : select q ρ s = some y
  not_silent : select q ρ s ≠ none
  stop_iff : ∀ stop, select q ρ s = some stop ↔ y = stop

theorem accept [Fintype Y] (q ρ s : Y → ℝ) (y : Y)
    (pass : q y ≤ ρ y) (win : ∀ c, c ≠ y → s c < s y) :
    Accepted q ρ s y := by
  have hs : Protocol.Strict q ρ s (some y) := ⟨pass, fun c hn _ => win c hn⟩
  have he := Protocol.strict_decodes (select_valid q ρ s) hs
  refine ⟨hs, ?_, he, by rw [he]; simp, fun stop => by rw [he]; simp⟩
  intro a
  constructor
  · exact fun hv => Protocol.strict_decodes hv hs
  · intro ha
    rw [ha, ← he]
    exact select_valid _ _ _

/-- Isotropic (2.3) on the present state, one group per label. -/
def quadratic [DecidableEq Y] (L : List S) (o : S → Y) (σ : ℝ) (h : RVec S) (y : Y) :=
  distSq L h (center L (Physical.readout L o y)) / σ^2

theorem activation_eq [DecidableEq Y] (L : List S) (o : S → Y) (σ κ : ℝ)
    (h : RVec S) (y : Y) :
    gaussian L σ h (Physical.readout L o y) =
      Real.exp (score (quadratic L o σ h) κ y - κ) := by
  rw [score, add_sub_cancel_right, quadratic, gaussian, ← neg_div, div_div, mul_comm (σ^2) 2]

/-- A single threshold independent of the current word and of the true label. -/
def threshold (L : List S) (σ : ℝ) : ℝ := ((L.length : ℝ) + 2) / σ^2

def offset [DecidableEq Y] (L : List S) (o : S → Y) (σ : ℝ) (y : Y) :=
  (2 / radius L (Physical.readout L o y)) / σ^2

theorem offset_pos [DecidableEq Y] (L : List S) (o : S → Y) (σ : ℝ) (hσ : 0 < σ) (y : Y) :
    0 < offset L o σ y :=
  div_pos (div_pos (by norm_num) (radius_pos _ _ (Physical.readout_nonzero L o y)))
    (pow_pos hσ _)

theorem encoded_norm [DecidableEq S] (L : List S) (s : S) :
    (Physical.normSq L (Physical.phi s) : ℝ) = (L.length : ℝ) + 1 := by
  rw [Physical.normSq, ← cast_dot, dotR]
  have hb (i : Option S) :
      realVec (Physical.phi s) i * realVec (Physical.phi s) i = 1 := by
    rcases Physical.bipolar s i with pos|neg
    · simp [realVec, pos]
    · simp [realVec, neg]
  have hsum (xs : List (Option S)) :
      (xs.map (fun _ => (1 : ℝ))).sum = (xs.length : ℝ) := by
    induction xs with
    | nil => simp
    | cons i xs ih => simp [ih, add_comm]
  simp only [hb, hsum, Physical.nodes_length, Nat.cast_add, Nat.cast_one]

theorem quadratic_eq [DecidableEq S] [DecidableEq Y] (L : List S)
    (nd : L.Nodup) (o : S → Y) (σ : ℝ) (s : S) (hs : s ∈ L) (y : Y) :
    quadratic L o σ (realVec (Physical.phi s)) y =
      if o s = y then threshold L σ - offset L o σ y
      else threshold L σ + offset L o σ y := by
  rw [quadratic, squared_distance L _ _ (Physical.readout_nonzero L o y),
      encoded_norm, Physical.readout_phi L nd o s hs y]
  split <;> simp only [threshold, offset, Int.cast_one, Int.cast_neg] <;> ring

/-- A common strictly positive training margin exists at each fixed stage.
The final field permits any other thresholds that admit the correct group. -/
structure Result [Fintype Y] (q : Y → ℝ) (ρ κ γ : ℝ) (y : Y) : Prop where
  pass : q y ≤ ρ - γ
  reject : ∀ c, c ≠ y → ρ + γ ≤ q c
  lead : ∀ c, c ≠ y → γ ≤ score q κ y - score q κ c
  actual : Accepted q (fun _ => ρ) (score q κ) y
  other_thresholds : ∀ τ : Y → ℝ, q y ≤ τ y → Accepted q τ (score q κ) y

theorem uniform_readout [DecidableEq S] [DecidableEq Y] [Fintype Y]
    (L : List S) (nd : L.Nodup) (o : S → Y) (σ κ : ℝ) (hσ : 0 < σ) (seed : S) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ s ∈ L,
      Result (quadratic L o σ (realVec (Physical.phi s))) (threshold L σ) κ γ (o s) := by
  obtain ⟨c, _, hc⟩ := Finset.exists_min_image (Finset.univ : Finset Y) (offset L o σ)
    ⟨o seed, Finset.mem_univ _⟩
  let γ := offset L o σ c
  have hγ : 0 < γ := offset_pos L o σ hσ c
  have lower (y : Y) : γ ≤ offset L o σ y := hc y (Finset.mem_univ y)
  refine ⟨γ, hγ, ?_⟩
  intro s hs
  let q := quadratic L o σ (realVec (Physical.phi s))
  have pass : q (o s) ≤ threshold L σ - γ := by
    unfold q
    rw [quadratic_eq L nd o σ s hs, if_pos rfl]
    exact sub_le_sub_left (lower (o s)) _
  have reject (y : Y) (hy : y ≠ o s) : threshold L σ + γ ≤ q y := by
    unfold q
    rw [quadratic_eq L nd o σ s hs, if_neg (Ne.symm hy)]
    exact add_le_add le_rfl (lower y)
  have lead (y : Y) (hy : y ≠ o s) : γ ≤ score q κ (o s) - score q κ y := by
    unfold score
    linarith [reject y hy]
  have win (y : Y) (hy : y ≠ o s) : score q κ y < score q κ (o s) := by
    linarith [lead y hy]
  exact ⟨pass, reject, lead, accept q _ _ _ (le_trans pass (sub_le_self _ hγ.le)) win,
    fun τ h => accept q τ _ _ h win⟩

/-! The only model data here are the current snapshot. Proofs of table
closure are erased and there is no dependence on the teacher in the
physical recurrence, threshold or selector. -/
variable [DecidableEq A]
abbrev Active (P : Snapshot A Y) := {x // x ∈ P.names}

structure Ready (P : Snapshot A Y) : Prop where
  nd : P.names.Nodup
  root : [] ∈ P.names
  closed : ∀ s ∈ P.names, ∀ a, (unpack P).step s a ∈ P.names

def tableMachine (P : Snapshot A Y) (ok : Ready P) : Machine A Y (Active P) :=
  restrictMachine (unpack P).machine P.names ok.root ok.closed

theorem table_eval (P : Snapshot A Y) (ok : Ready P) :
    (tableMachine P ok).eval = (unpack P).answer :=
  restrict_eval (unpack P).machine P.names ok.root ok.closed

theorem table_size (P : Snapshot A Y) (ok : Ready P) :
    Fintype.card (Option (Active P)) = P.names.length + 1 := by
  rw [Bridge.node_count P.names.attach (attach_nodup _ ok.nd) (attach_cover _),
      List.length_attach]

/-- Each pair consists of the symbol and its pre-clipping additive perturbation.
The alphabet itself supplies the finite enumeration used by drive. -/
def state (C : Alphabet A) (P : Snapshot A Y) (ok : Ready P)
    (w : List (A × RVec (Active P))) : RVec (Active P) :=
  letI : Fintype A := Fintype.ofList C.letters C.complete
  let M := tableMachine P ok
  run (Bridge.perturbed P.names.attach M.step) (realVec (Physical.phi M.root)) w

theorem state_exact (C : Alphabet A) (P : Snapshot A Y) (ok : Ready P)
    (w : List (A × RVec (Active P))) (noise : ∀ p ∈ w, ∀ i, |p.2 i| < 1) :
    let M := tableMachine P ok
    state C P ok w = realVec (Physical.phi (run M.step M.root (w.map Prod.fst))) := by
  letI : Fintype A := Fintype.ofList C.letters C.complete
  exact Bridge.perturbed_run P.names.attach (attach_nodup _ ok.nd) (attach_cover _)
    (tableMachine P ok).step (tableMachine P ok).root w noise

variable [DecidableEq Y] (C : Alphabet A) (F : Wd A → Y) (n : ℕ)

theorem trained_ready : Ready (snapshotTrain C F n) := by
  have hv : Online.Valid C (unpack (snapshotTrain C F n)) := by
    rw [snapshot_exact]
    exact (theorem_three C F n).valid
  exact ⟨hv.nd, hv.root, hv.closed⟩

/-- n is zero based. The second disjunct needs no label at the test word. -/
def Covered (w : Wd A) : Prop :=
  C.code w ≤ n ∨
    ∃ classes : List (Behavior F), (∀ c, c ∈ classes) ∧ cutoff C classes.length ≤ n

theorem covered_eval (w : Wd A) (hw : Covered C F n w) :
    (tableMachine (snapshotTrain C F n) (trained_ready C F n)).eval w = F w := by
  rw [table_eval, snapshot_exact]
  rcases hw with h | ⟨classes, hc, hn⟩
  · exact (theorem_three C F n).fit w h
  · rw [all_lengths C F classes hc n hn]

variable [Fintype Y]

/-- Single certificate for (4.4)-(4.7) and the covered-word conclusion of
(4.8). At each stage the same threshold, bias, variance and positive margin
work for *all* admitted words, including the empty word, and all allowed
perturbations. Result.actual also covers every permitted tie convention. -/
theorem trained_acceptance (σ κ : ℝ) (hσ : 0 < σ) :
    let P := snapshotTrain C F n
    let ok := trained_ready C F n
    let M := tableMachine P ok
    let L := P.names.attach
    Fintype.card (Option (Active P)) = (namesAt C F n).length + 1 ∧
    (∀ y, dotR L (center L (Physical.readout L M.out y))
                 (center L (Physical.readout L M.out y)) = 1) ∧
    ∃ γ : ℝ, 0 < γ ∧ ∀ w : List (A × RVec (Active P)),
      (∀ p ∈ w, ∀ i, |p.2 i| < 1) → Covered C F n (w.map Prod.fst) →
      let h := state C P ok w
      let q := quadratic L M.out σ h
      let y := F (w.map Prod.fst)
      h = realVec (Physical.phi (run M.step M.root (w.map Prod.fst))) ∧
      (∀ c, gaussian L σ h (Physical.readout L M.out c) =
        Real.exp (score q κ c - κ)) ∧
      Result q (threshold L σ) κ γ y := by
  intro P ok M L
  have nd := attach_nodup P.names ok.nd
  obtain ⟨γ, hγ, read⟩ := uniform_readout L nd M.out σ κ hσ M.root
  refine ⟨?_, fun y => unit_center _ _ (Physical.readout_nonzero L M.out y),
    γ, hγ, ?_⟩
  · rw [table_size P ok]
    have he : P.names = namesAt C F n := congrArg Net.names (snapshot_exact C F n)
    rw [he]
  · intro w noise enough h q y
    have trace := state_exact C P ok w noise
    refine ⟨trace, activation_eq L M.out σ κ h, ?_⟩
    have ans : M.eval (w.map Prod.fst) = y := covered_eval C F n _ enough
    have hread := read (run M.step M.root (w.map Prod.fst)) (attach_cover _ _)
    change Result (quadratic L M.out σ (state C P ok w)) (threshold L σ) κ γ y
    rw [trace, ← ans]
    exact hread

/-- Every actual valid protocol output is forced, even for a different
threshold vector, provided the correct group passes. -/
theorem trained_decision (σ κ : ℝ) (hσ : 0 < σ)
    (w : List (A × RVec (Active (snapshotTrain C F n))))
    (noise : ∀ p ∈ w, ∀ i, |p.2 i| < 1) (hw : Covered C F n (w.map Prod.fst)) :
    let P := snapshotTrain C F n
    let ok := trained_ready C F n
    let L := P.names.attach
    let q := quadratic L (tableMachine P ok).out σ (state C P ok w)
    let y := F (w.map Prod.fst)
    Accepted q (fun _ => threshold L σ) (score q κ) y ∧
      ∀ ρ : Y → ℝ, q y ≤ ρ y →
        ∀ a, Protocol.Valid q ρ (score q κ) a ↔ a = some y := by
  obtain ⟨_, _, _, _, h⟩ := trained_acceptance C F n σ κ hσ
  have r := (h w noise hw).2.2
  exact ⟨r.actual, fun ρ hp => (r.other_thresholds ρ hp).valid_iff⟩

/-- For an empty word read the initial encoded state without a dummy step. -/
theorem initial_decision (σ κ : ℝ) (hσ : 0 < σ) :
    let P := snapshotTrain C F n
    let M := tableMachine P (trained_ready C F n)
    let L := P.names.attach
    let q := quadratic L M.out σ (realVec (Physical.phi M.root))
    Accepted q (fun _ => threshold L σ) (score q κ) (F []) := by
  have hw : Covered C F n [] := Or.inl (Nat.zero_le _)
  exact (trained_decision C F n σ κ hσ [] (by simp) hw).1

end RC.EndToEnd

namespace RC.EndToEnd
open RC.Online
variable {A Y : Type} [DecidableEq A] [DecidableEq Y]

/-- The first merge picked on a mistaken word is literally the shortest
prefix whose reached name is earlier than that prefix. -/
theorem earliest_merge {C : Alphabet A} {N : Net A Y}
    {F : Wd A → Y} {n : ℕ} {w : Wd A}
    (h : Correct C F n N) (hw : C.code w = n+1) (wrong : N.answer w ≠ F w) :
    ∃ e, seek N [] w = some e ∧ Change C F N (update C N w (F w)) w e ∧
      C.code (N.reach (e.s ++ [e.a])) < C.code (e.s ++ [e.a]) ∧
      ∀ x z, w = x ++ z → x.length < (e.s ++ [e.a]).length → N.reach x = x := by
  obtain ⟨e,eq,hch⟩ := update_error h hw wrong
  have new : [] ++ w ∉ N.names := by
    intro hm
    have hl := h.seen _ hm
    change C.code w ≤ n at hl
    omega
  obtain ⟨e',eq',_,_,he⟩ := find_cut h.valid [] h.valid.root w new
  have eqe := Option.some.inj (eq'.symm.trans eq)
  subst e'
  refine ⟨e,eq,hch,?_,?_⟩
  · rw [reach_app,h.valid.access _ hch.source]
    exact he
  · intro x z fact lt
    have hl : x.length ≤ e.s.length := by simpa [Nat.lt_succ_iff] using lt
    have app : x ++ z = e.s ++ (e.a :: e.v) := by
      rw [← fact,hch.factor]
      simp
    have sub := congrArg (List.take x.length) app
    rw [List.take_left,List.take_append_of_le_length hl] at sub
    apply h.valid.access
    apply h.valid.prefix_named _ (e.s.drop x.length)
    rw [sub, List.length_take, min_eq_left hl, List.take_append_drop]
    exact hch.source
end RC.EndToEnd
