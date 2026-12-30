import Risk
/-! A finite domain for finding a smallest consistent table for an arbitrary
finite batch. Only the labelled words are queried. No efficiency claim. -/
set_option autoImplicit false
noncomputable section
namespace RC.Batch
open RC.Risk

variable {m C : ℕ}
def prefixes (D : Finset (History m)) :=
  insert ([] : History m) (D.biUnion (fun w => w.inits.toFinset))

def trie (D : Finset (History m)) (F : History m → Fin C) (y₀ : Fin C) :
    Machine (Fin m) (Fin C) ↥(prefixes D) where
  root := ⟨[],Finset.mem_insert_self _ _⟩
  step := fun p a =>
    if h : p.val ++ [a] ∈ prefixes D then ⟨p.val ++ [a], h⟩ else p
  out := fun p => if p.val ∈ D then F p.val else y₀

theorem prefix_run (D : Finset (History m)) (F : History m → Fin C) (y₀ : Fin C)
    (p : ↥(prefixes D)) (w : History m) (h : p.val ++ w ∈ D) :
    (run (trie D F y₀).step p w).val = p.val ++ w := by
  induction w generalizing p with
  | nil => simp
  | cons a w ih =>
    have hp : p.val ++ [a] ∈ prefixes D := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      exact ⟨_,h,List.mem_toFinset.mpr ((List.mem_inits _ _).mpr ⟨w,by simp⟩)⟩
    have st : (trie D F y₀).step p a = ⟨p.val ++ [a], hp⟩ := dif_pos hp
    rw [run_cons,st,ih _ (by simpa using h)]
    simp

theorem prefix_fit (D : Finset (History m)) (F : History m → Fin C) (y₀ : Fin C)
    (w : History m) (hw : w ∈ D) : (trie D F y₀).eval w = F w := by
  have eq := prefix_run D F y₀ (trie D F y₀).root w hw
  change (run (trie D F y₀).step (trie D F y₀).root w).val = w at eq
  unfold Machine.eval Machine.resp
  change (if (run (trie D F y₀).step (trie D F y₀).root w).val ∈ D then
    F (run (trie D F y₀).step (trie D F y₀).root w).val else y₀) = F w
  rw [eq,if_pos hw]

theorem minimum_table (D : Finset (History m)) (F : History m → Fin C) (y₀ : Fin C) :
    ∃ h : Model m C (prefixes D).card, (∀ w ∈ D, predict h w = F w) ∧
      ∀ j, ∀ t : Table m C j, (∀ w ∈ D, (machine t).eval w = F w) → h.1.val+1 ≤ j := by
  classical
  let R := Model m C (prefixes D).card
  let valid := Finset.univ.filter (fun h : R => ∀ w ∈ D, predict h w = F w)
  have existsValid : valid.Nonempty := by
    obtain ⟨h,e⟩ := numbered (K := (prefixes D).card) (trie D F y₀) (by simp)
    exact ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun w hw => by
      rw [e]; exact prefix_fit D F y₀ w hw⟩⟩
  obtain ⟨h,mem,least⟩ := Finset.exists_min_image valid (fun h => h.1.val+1) existsValid
  refine ⟨h,(Finset.mem_filter.mp mem).2,?_⟩
  intro j t ht
  cases j with
  | zero => exact Fin.elim0 t.1
  | succ i =>
    by_cases hi : i < (prefixes D).card
    · exact least ⟨⟨i,hi⟩,t⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)
    exact le_trans h.1.isLt (Nat.le_succ_of_le (le_of_not_gt hi))
end RC.Batch
