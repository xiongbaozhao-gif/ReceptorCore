import RC.Difference
import RC.Physical
import Mathlib.Data.Fintype.Option
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Exact real linear algebra for Theorem 2. The suffix uses the OLD transition
    operators. RC.Difference.local_inverse accounts for repeated visits to the
    edited transition in the new network. -/
set_option autoImplicit false
noncomputable section

namespace RC.Kernel
open RC.Difference
variable {A S Y : Type} [Finite S] [Finite Y]

def hot (s : S) : S → ℝ := Pi.basisFun ℝ S s

theorem hot_apply [DecidableEq S] (s i : S) :
    hot s i = if i = s then 1 else 0 := by
  rw [hot, Pi.basisFun_apply, Pi.single_apply]

theorem hot_injective : Function.Injective (hot (S := S)) :=
  (Pi.basisFun ℝ S).injective

/-- The matrix with column i equal to e_(f i), viewed as a real linear map. -/
def liftMap (f : S → Y) : (S → ℝ) →ₗ[ℝ] (Y → ℝ) :=
  (Pi.basisFun ℝ S).constr ℝ (fun i => hot (f i))

@[simp] theorem lift_hot (f : S → Y) (s : S) :
    liftMap f (hot s) = hot (f s) := by
  unfold liftMap hot
  rw [Basis.constr_basis]

def letter (M : Machine A Y S) (a : A) : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
  liftMap (fun i => M.step i a)

def suffix (M : Machine A Y S) : List A → (S → ℝ) →ₗ[ℝ] (S → ℝ)
  | [] => LinearMap.id
  | a :: u => (suffix M u).comp (letter M a)

def output (M : Machine A Y S) : (S → ℝ) →ₗ[ℝ] (Y → ℝ) := liftMap M.out

def observe (M : Machine A Y S) (z : List A) : (S → ℝ) →ₗ[ℝ] (Y → ℝ) :=
  (output M).comp (suffix M z)

omit [Finite Y] in
theorem suffix_hot (M : Machine A Y S) (z : List A) (s : S) :
    suffix M z (hot s) = hot (run M.step s z) := by
  induction z generalizing s with
  | nil => rfl
  | cons a z ih =>
    rw [suffix, LinearMap.comp_apply, letter, lift_hot, run_cons]
    exact ih _

omit [Finite Y] in
theorem suffix_append (M : Machine A Y S) (u v : List A) :
    suffix M (u ++ v) = (suffix M v).comp (suffix M u) := by
  apply (Pi.basisFun ℝ S).ext
  intro s
  change suffix M (u ++ v) (hot s) = suffix M v (suffix M u (hot s))
  rw [suffix_hot, run_append, suffix_hot, suffix_hot]

theorem observe_hot (M : Machine A Y S) (z : List A) (s : S) :
    observe M z (hot s) = hot (M.resp s z) := by
  rw [observe, LinearMap.comp_apply, suffix_hot, output, lift_hot]
  rfl

/-- The intersection is taken in the lattice of real subspaces. -/
def protectedSpace (O : WordOrder A) (M : Machine A Y S) (v : List A) :
    Submodule ℝ (S → ℝ) :=
  ⨅ z : List A, ⨅ _ : O.lt z v, LinearMap.ker (observe M z)

theorem protected_iff (O : WordOrder A) (M : Machine A Y S) (r q : S) (v : List A) :
    hot r - hot q ∈ protectedSpace O M v ↔
      ∀ z, O.lt z v → M.resp r z = M.resp q z := by
  simp only [protectedSpace, Submodule.mem_iInf, LinearMap.mem_ker, map_sub,
    observe_hot, sub_eq_zero, hot_injective.eq_iff]

theorem invisible_iff (O : WordOrder A) (M : Machine A Y S)
    (s : S) (a : A) (r : S) (v : List A) :
    Invisible O M s a r v ↔ hot r - hot (M.step s a) ∈ protectedSpace O M v :=
  (protected_iff O M r (M.step s a) v).symm

/-- Equation (4.6) including both the earlier-word guarantee and the new label. -/
theorem kernel_local_inverse [DecidableEq S] [DecidableEq A]
    {O : WordOrder A} {M : Machine A Y S} {s : S} {α : List A}
    (ha : LeastAccess O M s α) (a : A) (r : S) (v : List A) (y : Y) :
    ((∀ x, O.lt x (α ++ a :: v) → (redirect M s a r).eval x = M.eval x) ∧
      (redirect M s a r).eval (α ++ a :: v) = y) ↔
    hot r - hot (M.step s a) ∈ protectedSpace O M v ∧
      observe M v (hot r) = hot y := by
  rw [local_inverse ha a r v y, invisible_iff, observe_hot, hot_injective.eq_iff]

local instance optionFinite (α : Type) [Finite α] : Finite (Option α) := by
  letI : Fintype α := Fintype.ofFinite α
  infer_instance

/-- Cast the actual integer physical matrix, preserving the row and column order. -/
def castMatrix (U : Option S → Option S → ℤ) :
    (Option S → ℝ) →ₗ[ℝ] (Option S → ℝ) :=
  (Pi.basisFun ℝ (Option S)).constr ℝ (fun j i => (U i j : ℝ))

theorem castMatrix_apply (U : Option S → Option S → ℤ) (i j : Option S) :
    castMatrix U (hot j) i = (U i j : ℝ) := by
  unfold castMatrix hot
  rw [Basis.constr_basis]

/-- Nonzero integer outer products have one-dimensional image over the reals. -/
theorem cast_rank (U : Option S → Option S → ℤ) (h : Physical.rankOne U) :
    Module.finrank ℝ (LinearMap.range (castMatrix U)) = 1 := by
  obtain ⟨⟨u, v, factor⟩, i, j, nonzero⟩ := h
  have hn : u i * v j ≠ 0 := (factor i j) ▸ nonzero
  have hv : (v j : ℝ) ≠ 0 := by exact_mod_cast (right_ne_zero_of_mul hn)
  let col : Option S → ℝ := fun t => (u t : ℝ)
  have hu : col ≠ 0 := by
    intro hz
    have h0 : (u i : ℝ) = 0 := congrFun hz i
    exact (left_ne_zero_of_mul hn) (by exact_mod_cast h0)
  let row : (Option S → ℝ) →ₗ[ℝ] ℝ :=
    (Pi.basisFun ℝ (Option S)).constr ℝ (fun t => (v t : ℝ))
  have row_eq : ∀ t, row (hot t) = (v t : ℝ) := by
    intro t
    unfold row hot
    rw [Basis.constr_basis]
  have ef : castMatrix U = row.smulRight col := by
    apply (Pi.basisFun ℝ (Option S)).ext
    intro t
    change castMatrix U (hot t) = row.smulRight col (hot t)
    rw [LinearMap.smulRight_apply, row_eq]
    funext s
    rw [castMatrix_apply, factor, Int.cast_mul, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  have exactRange : LinearMap.range (castMatrix U) = Submodule.span ℝ {col} := by
    apply le_antisymm
    · intro x hx
      obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hx
      rw [← hz, ef, LinearMap.smulRight_apply]
      exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      have hmem := LinearMap.mem_range_self (castMatrix U) (hot j)
      rw [ef, LinearMap.smulRight_apply, row_eq] at hmem
      have hm := (LinearMap.range (row.smulRight col)).smul_mem (v j : ℝ)⁻¹ hmem
      rw [inv_smul_smul₀ hv] at hm
      rw [ef]
      exact hm
  rw [exactRange]
  exact finrank_span_singleton hu

theorem physical_rank [DecidableEq S] (L : List S) (nd : L.Nodup) (s : S) (hs : s ∈ L)
    (δ δ' : S → A → S) (a : A) (same : ∀ i, i ≠ s → δ' i a = δ i a)
    (diff : δ' s a ≠ δ s a) :
    Module.finrank ℝ (LinearMap.range
      (castMatrix (fun i j => Physical.D L δ' a i j - Physical.D L δ a i j))) = 1 :=
  cast_rank _ (Physical.physical_rank_one L nd s hs δ δ' a same diff)

end RC.Kernel
