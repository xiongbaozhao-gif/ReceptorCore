import BatchPhysical

/-! Final manuscript §4.5.3. All CSP variables have finite domains.
The paper numbers the root 1, written 0 here (zero-based Fin k).
Only prefixes of supervised words are assigned a state. -/
set_option autoImplicit false
noncomputable section
namespace RC.Capacity
open RC.Risk RC.Batch RC.SampleLink RC.BatchPhysical

variable {m C j k K : ℕ} {D : Finset (History m)} {F : History m → Fin C}

theorem member_prefix {w : History m} (hw : w ∈ D) : w ∈ prefixes D :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨w, hw, List.mem_toFinset.mpr ((List.mem_inits _ _).mpr ⟨[], by simp⟩)⟩)

theorem predecessor {w : History m} {a : Fin m} (hw : w ++ [a] ∈ prefixes D) :
    w ∈ prefixes D := by
  have hn : w ++ [a] ≠ [] := by simp
  obtain ⟨u,hu,mem⟩ := Finset.mem_biUnion.mp ((Finset.mem_insert.mp hw).resolve_left hn)
  have h := (List.mem_inits _ _).mp (List.mem_toFinset.mp mem)
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨u,hu,List.mem_toFinset.mpr ((List.mem_inits _ _).mpr
      ((List.prefix_append w [a]).trans h))⟩)

/-- One root, shared transitions and outputs, and unknown prefix states.
There is no substitution of a known transition table or true state here. -/
structure Rows (D : Finset (History m)) (F : History m → Fin C) (t : Table m C k)
    (z : ↥(prefixes D) → Fin k) : Prop where
  root : t.1.val = 0
  init : z ⟨[],Finset.mem_insert_self _ _⟩ = t.1
  step : ∀ p : ↥(prefixes D), ∀ a : Fin m, ∀ h : p.val ++ [a] ∈ prefixes D,
    z ⟨p.val ++ [a],h⟩ = t.2.1 (z p,a)
  supervised : ∀ w, ∀ hw : w ∈ D, t.2.2 (z ⟨w,member_prefix hw⟩) = F w

def Feasible (D : Finset (History m)) (F : History m → Fin C) (k : ℕ) : Prop :=
  ∃ t : Table m C k, ∃ z, Rows D F t z

def First (D : Finset (History m)) (F : History m → Fin C) (k : ℕ) : Prop :=
  Feasible D F k ∧ ∀ j, Feasible D F j → k ≤ j

def AtMost (D : Finset (History m)) (F : History m → Fin C) (k : ℕ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (M : Machine (Fin m) (Fin C) S),
    Fintype.card S ≤ k ∧ ∀ w ∈ D, M.eval w = F w

variable {t : Table m C k} {z : ↥(prefixes D) → Fin k}

theorem state_exact (rows : Rows D F t z) (w : History m) (hw : w ∈ prefixes D) :
    run (machine t).step (machine t).root w = z ⟨w,hw⟩ := by
  induction w using List.reverseRecOn with
  | nil => exact rows.init.symm
  | append_singleton w a ih =>
    rw [run_append,ih (predecessor hw),run_cons,run_nil]
    exact (rows.step ⟨w,predecessor hw⟩ a hw).symm

theorem fit (rows : Rows D F t z) : ∀ w ∈ D, (machine t).eval w = F w := by
  intro w hw
  rw [Machine.eval,Machine.resp,state_exact rows w (member_prefix hw)]
  exact rows.supervised w hw

theorem assign (t : Table m C k) (root : t.1.val = 0)
    (ok : ∀ w ∈ D, (machine t).eval w = F w) :
    Rows D F t (fun p => run (machine t).step (machine t).root p.val) := by
  refine ⟨root,rfl,?_,fun w hw => ok w hw⟩
  intro p a _
  dsimp only
  rw [run_append,run_cons,run_nil]
  rfl

/-- Extend to k positions by padding unreachable states. A permutation of
the old labels first sends the old initial state to index zero. -/
theorem rename_pad (s : Table m C j) (hk : j ≤ k) :
    ∃ t : Table m C k, t.1.val = 0 ∧ (machine t).eval = (machine s).eval := by
  let zero : Fin j := ⟨0,lt_of_le_of_lt (Nat.zero_le _) s.1.isLt⟩
  let e := Equiv.swap s.1 zero
  let f : Fin j → Fin k := fun x => Fin.castLE hk (e x)
  let g : Fin k → Fin j := fun x => if h : x.val < j then e.symm ⟨x.val,h⟩ else s.1
  have left (x : Fin j) : g (f x) = x := by
    unfold f g
    rw [dif_pos (show (Fin.castLE hk (e x)).val < j from (e x).isLt)]
    exact e.symm_apply_apply x
  let t : Table m C k :=
    (f s.1, fun p => f (s.2.1 (g p.1,p.2)), fun x => s.2.2 (g x))
  refine ⟨t,?_,?_⟩
  · change (e s.1).val = 0
    unfold e
    rw [Equiv.swap_apply_left]
  have trace (w : History m) (x : Fin j) :
      run (machine t).step (f x) w = f (run (machine s).step x w) := by
    induction w generalizing x with
    | nil => rfl
    | cons a u ih =>
      have step : (machine t).step (f x) a = f ((machine s).step x a) := by
        change f (s.2.1 (g (f x),a)) = _
        rw [left]
        rfl
      rw [run_cons,step,ih,run_cons]
  funext w
  change s.2.2 (g (run (machine t).step (f s.1) w)) =
    s.2.2 (run (machine s).step s.1 w)
  rw [trace,left]

theorem from_table (s : Table m C j) (hk : j ≤ k)
    (ok : ∀ w ∈ D, (machine s).eval w = F w) : Feasible D F k := by
  obtain ⟨t',h₀,e⟩ := rename_pad s hk
  exact ⟨t',_,assign t' h₀ (by rw [e]; exact ok)⟩

theorem theorem_4_9 (D : Finset (History m)) (F : History m → Fin C) (k : ℕ) :
    Feasible D F k ↔ AtMost D F k := by
  constructor
  · rintro ⟨t',z',rows⟩
    exact ⟨Fin k,inferInstance,machine t',le_of_eq (Fintype.card_fin _),fit rows⟩
  · rintro ⟨S,inst,M,small,ok⟩
    obtain ⟨h,e⟩ := numbered M small
    exact from_table h.2 h.1.isLt (fun w hw => (congrFun e w).trans (ok w hw))

theorem observed_only {G : History m → Fin C} (same : ∀ w ∈ D, F w = G w) :
    Feasible D F k ↔ Feasible D G k := by
  rw [theorem_4_9,theorem_4_9]
  constructor
  · rintro ⟨S,inst,M,small,ok⟩
    exact ⟨S,inst,M,small,fun w hw => (ok w hw).trans (same w hw)⟩
  · rintro ⟨S,inst,M,small,ok⟩
    exact ⟨S,inst,M,small,fun w hw => (ok w hw).trans (same w hw).symm⟩

theorem prefix_capacity (D : Finset (History m)) (F : History m → Fin C) :
    Feasible D F (prefixes D).card := by
  rw [theorem_4_9]
  exact ⟨↥(prefixes D),inferInstance,trie D F (F []),by simp,prefix_fit D F (F [])⟩

theorem first_exists (D : Finset (History m)) (F : History m → Fin C) :
    ∃ k ≤ (prefixes D).card, First D F k := by
  obtain ⟨j,le,s,small⟩ := attainable F D
  refine ⟨j,le,from_table s le_rfl small.1,?_⟩
  rintro i ⟨u,v,r⟩
  exact small.2 _ _ (fit r)

theorem first_minimal (first : First D F k) (rows : Rows D F t z) : Least F D t :=
  ⟨fit rows,fun _ s ok => first.2 _ (from_table s le_rfl ok)⟩

theorem first_to_all_lengths (first : First D F k) (rows : Rows D F t z)
    (truth : ∃ h : Model m C K, predict h = F)
    (cover : ∀ w, w.length ≤ 2*K-2 → w ∈ D)
    (v κ : ℝ) (hv : 0 < v) :
    k ≤ K ∧ Fintype.card (Option (Fin k)) = k + 1 ∧
    ∀ w, prediction t v κ w = some (F w) :=
  theorem_4_12 D F truth cover t (first_minimal first rows) v κ hv

end RC.Capacity
