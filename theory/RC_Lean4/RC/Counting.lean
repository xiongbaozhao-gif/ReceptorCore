import RC.Generalization

/-! A counting lemma for the first previously existing edge rewritten in each round. -/
set_option autoImplicit false
namespace RC

private theorem uniform_flatMap_length {α β : Type} (xs : List α)
    (f : α → List β) (n : Nat) (h : ∀ x ∈ xs, (f x).length = n) :
    (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun y hy => h y (List.mem_cons.mpr (.inr hy)))
    rw [List.flatMap_cons, List.length_append, h₁, h₂, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

/-- Charge a correction to its old (source, symbol, target) triple. Every
source and symbol must retain the final target as an uncharged option.
A duplicate-free list of such charges fits in the other slots. -/
theorem charge_bound {A S : Type} (Q : List S) (letters : List A)
    (δ : S → A → S) (charges : List (S × A × S))
    (nd : charges.Nodup) (hcl : ∀ s ∈ Q, ∀ a, δ s a ∈ Q)
    (hmem : ∀ t ∈ charges, t.1 ∈ Q ∧ t.2.1 ∈ letters ∧ t.2.2 ∈ Q ∧ δ t.1 t.2.1 ≠ t.2.2) :
    charges.length ≤ letters.length * Q.length * (Q.length - 1) := by
  classical
  let row (a : A) (s : S) := (Q.erase (δ s a)).map (fun t => (s, a, t))
  let block (a : A) := Q.flatMap (row a)
  let slots := letters.flatMap block
  have hlen : slots.length = letters.length * Q.length * (Q.length - 1) := by
    rw [Nat.mul_assoc]
    apply uniform_flatMap_length
    intro a _
    apply uniform_flatMap_length
    intro s hs
    unfold row
    rw [List.length_map, List.length_erase_of_mem (hcl s hs a)]
  have hslots : ∀ t ∈ charges, t ∈ slots := by
    rintro ⟨s,a,r⟩ ht
    obtain ⟨hs,ha,hr,he⟩ := hmem (s,a,r) ht
    refine List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨s, hs, ?_⟩⟩
    have hn : r ≠ δ s a := Ne.symm he
    exact List.mem_map.mpr ⟨r, (List.mem_erase_of_ne hn).mpr hr, rfl⟩
  rw [← hlen]
  exact length_of_embedding charges slots id nd hslots (fun _ _ _ _ e => e)

end RC
