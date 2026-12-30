import Certificate
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
§§3.3.2–3.3.5, Theorems 4.4 and 4.5.  A direct finite elimination proof.
The row set at a pivot consists of the rows with zero pivot coefficient
and all negative/positive pairs. Unused indices encode trivial inequalities.
-/
set_option autoImplicit false
noncomputable section
namespace RC.FarkasFull
open RC.Certificate
variable {I J K : Type} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

abbrev Rows (I : Type) := I ⊕ (I × I)

def unitRow [DecidableEq I] (i k : I) : F := if i = k then 1 else 0

def eliminate [DecidableEq I] (u : I → F) : Rows I → I → F
  | .inl i => fun k => if u i = 0 then unitRow i k else 0
  | .inr (i,j) => fun k =>
      if u i < 0 ∧ 0 < u j then u j * unitRow i k + (-u i) * unitRow j k else 0

section
variable [DecidableEq I]

theorem row_nonnegative (u : I → F) (q : Rows I) (k : I) : 0 ≤ eliminate u q k := by
  have he (i : I) : 0 ≤ unitRow (F := F) i k := by
    unfold unitRow
    split
    · exact zero_le_one
    · exact le_rfl
  rcases q with i | ⟨i,j⟩
  · simp only [eliminate]
    split
    · exact he _
    · exact le_rfl
  · simp only [eliminate]
    split
    next h =>
      exact add_nonneg (mul_nonneg h.2.le (he _)) (mul_nonneg (neg_nonneg.mpr h.1.le) (he _))
    · exact le_rfl

variable [Fintype I]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem dot_unit (i : I) (r : I → F) : dot (unitRow i) r = r i := by
  simp [dot,unitRow,ite_mul]

omit [IsStrictOrderedRing F] in
theorem dot_zero_row (u r : I → F) (i : I) (h : u i = 0) :
    dot (eliminate u (.inl i)) r = r i := by
  simp [eliminate,h,dot_unit]

omit [IsStrictOrderedRing F] in
theorem dot_pair (u r : I → F) (i j : I) (hi : u i < 0) (hj : 0 < u j) :
    dot (eliminate u (.inr (i,j))) r = u j * r i + (-u i) * r j := by
  have e : dot (eliminate u (.inr (i,j))) r =
      u j * dot (unitRow i) r + (-u i) * dot (unitRow j) r := by
    simp only [eliminate, if_pos (And.intro hi hj), dot, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  rw [e,dot_unit,dot_unit]

omit [IsStrictOrderedRing F] in
theorem eliminated (u : I → F) (q : Rows I) : dot (eliminate u q) u = 0 := by
  rcases q with i | ⟨i,j⟩
  · by_cases h : u i = 0
    · exact (dot_zero_row u u i h).trans h
    · simp [dot,eliminate,h]
  · by_cases h : u i < 0 ∧ 0 < u j
    · rw [dot_pair u u i j h.1 h.2]
      ring
    · simp [dot,eliminate,h]

/-- Finite lower and upper bounds have a common point if all pairs are
compatible. The empty and one-sided systems do not require default extrema. -/
theorem back_substitute (u r : I → F)
    (h : ∀ q, 0 ≤ dot (eliminate u q) r) : ∃ z, ∀ i, u i * z ≤ r i := by
  let lows := Finset.univ.filter (fun i => u i < 0)
  let highs := Finset.univ.filter (fun i => 0 < u i)
  have exists_point :
      ∃ z, (∀ i, u i < 0 → r i / u i ≤ z) ∧ (∀ i, 0 < u i → z ≤ r i / u i) := by
    by_cases lo : lows.Nonempty
    · obtain ⟨a,ha,H⟩ := Finset.exists_max_image lows (fun i => r i / u i) lo
      have neg : u a < 0 := (Finset.mem_filter.mp ha).2
      refine ⟨r a / u a, fun i hi => H i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩), ?_⟩
      intro j hj
      have hh := h (.inr (a,j))
      rw [dot_pair u r a j neg hj] at hh
      rw [le_div_iff₀ hj, div_mul_eq_mul_div, div_le_iff_of_neg neg]
      linarith
    · have none (i : I) (hi : u i < 0) : False :=
        lo ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      by_cases up : highs.Nonempty
      · obtain ⟨a,_,H⟩ := Finset.exists_min_image highs (fun i => r i / u i) up
        exact ⟨r a / u a, fun i hi => (none i hi).elim,
          fun i hi => H i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩
      · exact ⟨0, fun i hi => (none i hi).elim,
          fun i hi => (up ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩).elim⟩
  obtain ⟨z,lo,up⟩ := exists_point
  refine ⟨z,fun i => ?_⟩
  rw [mul_comm]
  rcases lt_trichotomy (u i) 0 with neg|zero|pos
  · exact (div_le_iff_of_neg neg).mp (lo i neg)
  · have hh := h (.inl i)
    rw [dot_zero_row u r i zero] at hh
    simpa [zero] using hh
  · exact (le_div_iff₀ pos).mp (up i pos)

end

/-- The unknown stays in a fixed ambient type throughout elimination.
Only the set of currently active columns changes. -/
def cols (s : Finset J) (A : I → J → F) (x : J → F) (i : I) : F := ∑ j ∈ s, A i j * x j

def combine [Fintype I] (M : K → I → F) (A : I → J → F) (q : K) (j : J) : F :=
  dot (M q) (fun i => A i j)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem residual [Fintype I] (s : Finset J) (M : K → I → F) (A : I → J → F)
    (x : J → F) (b : I → F) (q : K) :
    dot (M q) (fun i => b i - cols s A x i) =
      mul M b q - cols s (combine M A) x q := by
  simp only [dot,cols,mul,combine,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,
    Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (t := s)]

theorem extend_point [DecidableEq J] [Fintype I] {s : Finset J} {a : J} (ha : a ∉ s)
    (A : I → J → F) (b : I → F) (x : J → F) (z : F)
    (h : ∀ i, A i a * z ≤ b i - cols s A x i) :
    ∃ y, ∀ i, cols (insert a s) A y i ≤ b i := by
  refine ⟨fun j => if j = a then z else x j, fun i => ?_⟩
  have eq : cols s A (fun j => if j = a then z else x j) i = cols s A x i := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [if_neg (show j ≠ a from fun hj' => ha (hj' ▸ hj))]
  unfold cols at eq ⊢
  rw [Finset.sum_insert ha, eq]
  simp only [if_pos rfl]
  exact le_sub_iff_add_le.mp (h i)

theorem pivot_step [DecidableEq I] [Fintype I] [DecidableEq J]
    {s : Finset J} {a : J} (ha : a ∉ s) (A : I → J → F) (b : I → F) :
    let M := eliminate (fun i => A i a)
    (∃ x, ∀ q, cols s (combine M A) x q ≤ mul M b q) →
    ∃ y, ∀ i, cols (insert a s) A y i ≤ b i := by
  rintro M ⟨x,hx⟩
  obtain ⟨z,hz⟩ := back_substitute (fun i => A i a) (fun i => b i - cols s A x i)
    (fun q => by rw [residual]; exact sub_nonneg.mpr (hx q))
  exact extend_point ha A b x z hz

/-- A certificate obtained for the smaller system is pulled back with the
transpose of the same nonnegative row map that eliminated the pivot. -/
theorem lift_certificate [DecidableEq I] [Fintype I] [DecidableEq J]
    (s : Finset J) (a : J) (A : I → J → F) (b : I → F) :
    let M := eliminate (fun i => A i a)
    (∃ p, (∀ q, 0 ≤ p q) ∧ (∀ j ∈ s, tmul (combine M A) p j = 0) ∧
      0 < -dot p (mul M b)) →
    ∃ p, (∀ i, 0 ≤ p i) ∧ (∀ j ∈ insert a s, tmul A p j = 0) ∧ 0 < -dot p b := by
  rintro M ⟨p,hp,hz,hb⟩
  refine ⟨tmul M p, ?_, ?_, ?_⟩
  · intro i
    exact Finset.sum_nonneg (fun q _ => mul_nonneg (hp q) (row_nonnegative _ q i))
  · intro j hj
    change dot (tmul M p) (fun i => A i j) = 0
    rw [← transpose]
    rcases Finset.mem_insert.mp hj with rfl|hj'
    · have kill (q : Rows I) : mul M (fun i => A i j) q = 0 :=
        eliminated (fun i => A i j) q
      simp [dot,kill]
    · exact hz j hj'
  · rwa [← transpose]

theorem alternative (s : Finset J) :
    ∀ {U : Type} [Fintype U] (A : U → J → F) (b : U → F),
    (∃ x, ∀ i, cols s A x i ≤ b i) ∨
    (∃ p, (∀ i, 0 ≤ p i) ∧ (∀ j ∈ s, tmul A p j = 0) ∧ 0 < -dot p b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro U inst A b
    by_cases h : ∀ i, 0 ≤ b i
    · exact Or.inl ⟨fun _ => 0, fun i => by simpa [cols] using h i⟩
    · obtain ⟨i,hi⟩ := not_forall.mp h
      refine Or.inr ⟨unitRow i, ?_, ?_, ?_⟩
      · intro k
        unfold unitRow
        split
        · exact zero_le_one
        · exact le_rfl
      · simp
      · rw [dot_unit]
        exact neg_pos.mpr (lt_of_not_ge hi)
  | @insert a s ha ih =>
    intro U inst A b
    let M := eliminate (fun i => A i a)
    rcases ih (combine M A) (mul M b) with feasible|bad
    · exact Or.inl (pivot_step ha A b feasible)
    · exact Or.inr (lift_certificate s a A b bad)

/-- The real linear theorem (4.2), also valid over ordered fields. -/
theorem equation_4_2 [Fintype I] [Fintype J] (A : I → J → F) (b : I → F) :
    (¬ ∃ x, ∀ i, mul A x i ≤ b i) ↔
    ∃ p, (∀ i, 0 ≤ p i) ∧ (∀ j, tmul A p j = 0) ∧ 0 < -dot p b := by
  constructor
  · intro infeas
    rcases alternative Finset.univ A b with good|⟨p,hp,hz,hb⟩
    · exact (infeas good).elim
    · exact ⟨p,hp,fun j => hz j (Finset.mem_univ j),hb⟩
  · rintro ⟨p,hp,hz,hb⟩ ⟨x,hx⟩
    exact supported_conflict hp hz hb ⟨x,fun i _ => hx i⟩

section Repair
variable [Fintype K]

/-- Maximum nonnegative relaxation per activated edit. With no candidate
edits the maximum is zero. -/
def maxGain (r : K → ℝ) :=
  (insert (0 : ℝ) (Finset.univ.image r)).max' (Finset.insert_nonempty _ _)

theorem gain_nonnegative (r : K → ℝ) : 0 ≤ maxGain r :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem le_gain (r : K → ℝ) (k : K) : r k ≤ maxGain r :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))

theorem gain_exact [Nonempty K] (r : K → ℝ) :
    maxGain r = Finset.univ.sup' Finset.univ_nonempty (fun k => max (r k) 0) := by
  apply le_antisymm
  · unfold maxGain
    apply Finset.max'_le
    intro z hz
    rcases Finset.mem_insert.mp hz with h|h
    · obtain ⟨k⟩ := ‹Nonempty K›
      rw [h]
      exact (le_max_right (r k) 0).trans (Finset.le_sup' (fun i => max (r i) 0) (Finset.mem_univ k))
    · obtain ⟨k,_,e⟩ := Finset.mem_image.mp h
      rw [← e]
      exact (le_max_left (r k) 0).trans (Finset.le_sup' (fun i => max (r i) 0) (Finset.mem_univ k))
  · apply Finset.sup'_le
    intro k _
    exact max_le (le_gain r k) (gain_nonnegative r)

def count (y : K → ℝ) := (Finset.univ.filter (fun k => y k = 1)).card

theorem binary_sum (y : K → ℝ) (bin : ∀ k, y k = 0 ∨ y k = 1) :
    ∑ k, y k = (count y : ℝ) := by
  unfold count
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro k _
  rcases bin k with h|h <;> simp [h]

theorem gain_bound (r y : K → ℝ) (bin : ∀ k, y k = 0 ∨ y k = 1) :
    dot r y ≤ maxGain r * (count y : ℝ) := by
  rw [← binary_sum y bin, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_right (le_gain r k)
  rcases bin k with h|h <;> simp [h]

variable [Fintype I] [Fintype J] {A : I → J → ℝ} {D : I → K → ℝ} {b p : I → ℝ}

/-- Every feasible binary edit passes the cut and must activate at least
the stated number of candidate changes. -/
theorem edit_count (hp : ∀ i, 0 ≤ p i) (hz : ∀ j, tmul A p j = 0)
    (gap : 0 < -dot p b) (y : K → ℝ) (bin : ∀ k, y k = 0 ∨ y k = 1)
    (feas : ∃ x, ∀ i, mul A x i ≤ b i + mul D y i) :
    0 < maxGain (tmul D p) ∧
    ⌈-dot p b / maxGain (tmul D p)⌉₊ ≤ count y := by
  have bound := (repair_cut hp hz y feas).trans (gain_bound (tmul D p) y bin)
  have pos : 0 < maxGain (tmul D p) := by
    by_contra h
    have hzero := le_antisymm (le_of_not_gt h) (gain_nonnegative _)
    rw [hzero,zero_mul] at bound
    exact (not_lt_of_ge bound) gap
  exact ⟨pos,Nat.ceil_le.mpr ((div_le_iff₀ pos).mpr (by rwa [mul_comm]))⟩

theorem no_edit (hp : ∀ i, 0 ≤ p i) (hz : ∀ j, tmul A p j = 0)
    (gap : 0 < -dot p b) (zero : maxGain (tmul D p) = 0) :
    ¬ ∃ y : K → ℝ, (∀ k, y k = 0 ∨ y k = 1) ∧
      ∃ x, ∀ i, mul A x i ≤ b i + mul D y i := by
  rintro ⟨y,bin,feas⟩
  exact (ne_of_gt (edit_count hp hz gap y bin feas).1) zero

end Repair
end RC.FarkasFull
