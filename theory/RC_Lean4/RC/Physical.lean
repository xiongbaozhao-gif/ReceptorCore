import RC.Core
/-! Finite bipolar implementation, physical update and the exact simplex face.
    No analytic library is required. Unit-centre comparisons are expressed after
    clearing positive squared norms and using the increasing map u ↦ u |u|. -/
set_option autoImplicit false
namespace RC.Physical
variable {A Y S : Type}

-- none is the permanently positive coordinate, some i is the coordinate for state i.
def nodes (L : List S) : List (Option S) := none :: L.map some

theorem nodes_length (L : List S) : (nodes L).length = L.length + 1 := by
  simp [nodes]

theorem nodes_complete (L : List S) (all : ∀ i, i ∈ L) (j : Option S) : j ∈ nodes L := by
  cases j with
  | none => exact List.Mem.head _
  | some i => exact List.Mem.tail _ (List.mem_map.mpr ⟨i, all i, rfl⟩)

theorem nodes_nodup (L : List S) (nd : L.Nodup) : (nodes L).Nodup := by
  have aux : (L.map some).Nodup := by
    induction L with
    | nil => simp
    | cons i tail ih =>
      obtain ⟨hi, ht⟩ := List.nodup_cons.mp nd
      simp [List.nodup_cons, List.mem_map, hi, ih ht]
  exact List.nodup_cons.mpr ⟨by simp [List.mem_map], aux⟩

def sumZ (L : List S) (f : S → Int) : Int :=
  L.foldr (fun s z => f s + z) 0

theorem sumZ_sub (L : List S) (f g : S → Int) :
    sumZ L (fun s => f s - g s) = sumZ L f - sumZ L g := by
  induction L with
  | nil => rfl
  | cons i tail ih =>
    change f i - g i + sumZ tail _ = f i + sumZ tail f - (g i + sumZ tail g)
    omega

theorem sumZ_twice (L : List S) (f : S → Int) :
    sumZ L (fun s => 2 * f s) = 2 * sumZ L f := by
  induction L with
  | nil => rfl
  | cons i tail ih =>
    change 2 * f i + sumZ tail _ = 2 * (f i + sumZ tail f)
    omega

abbrev Vec (S : Type) := Option S → Int

def dot (L : List S) (w h : Vec S) : Int :=
  w none * h none + sumZ L (fun s => w (some s) * h (some s))

theorem dot_sub (L : List S) (f g h : Vec S) :
    dot L (fun j => f j - g j) h = dot L f h - dot L g h := by
  unfold dot
  simp only [Int.sub_mul]
  rw [sumZ_sub]
  omega

theorem dot_twice (L : List S) (f h : Vec S) :
    dot L (fun j => 2 * f j) h = 2 * dot L f h := by
  unfold dot
  simp only [Int.mul_assoc]
  rw [sumZ_twice]
  omega

def bit {X : Type} [DecidableEq X] (i j : X) : Int := if i = j then 1 else 0
def signBit [DecidableEq S] (i j : S) : Int := if i = j then 1 else -1

def phi [DecidableEq S] (i : S) : Vec S
  | none => 1
  | some j => signBit i j

theorem bipolar [DecidableEq S] (i : S) (j : Option S) :
    phi i j = 1 ∨ phi i j = -1 := by
  cases j with
  | none => exact Or.inl rfl
  | some t => by_cases h : i = t <;> simp [phi, signBit, h]

def row (L : List S) (f : S → Int) : Vec S
  | none => sumZ L f - 1
  | some j => f j

theorem cancel_except [DecidableEq S] (L : List S) (nd : L.Nodup)
    (f : S → Int) (i : S) :
    sumZ L f + sumZ L (fun j => f j * signBit i j) =
      if i ∈ L then 2 * f i else 0 := by
  induction L with
  | nil => simp [sumZ]
  | cons t tail ih =>
    obtain ⟨ht, hn⟩ := List.nodup_cons.mp nd
    specialize ih hn
    change f t + sumZ tail f + (f t * signBit i t + sumZ tail _) = _
    by_cases hit : i = t
    · subst i
      rw [if_neg ht] at ih
      rw [if_pos (by simp), show signBit t t = 1 by simp [signBit], Int.mul_one]
      omega
    · rw [show signBit i t = -1 by simp [signBit, hit], Int.mul_neg_one]
      simp only [List.mem_cons, hit, false_or]
      omega

theorem row_phi [DecidableEq S] (L : List S) (nd : L.Nodup) (f : S → Int)
    (i : S) (hi : i ∈ L) :
    dot L (row L f) (phi i) = 2 * f i - 1 := by
  have hc := cancel_except L nd f i
  rw [if_pos hi] at hc
  change (sumZ L f - 1) * 1 + sumZ L (fun j => f j * signBit i j) = _
  rw [Int.mul_one]
  omega

section Dynamics
variable [DecidableEq S]

def W (i j : Option S) : Int := if i = j then 2 else 0

def matrix (L : List S) (δ : S → A → S) (a : A) : Option S → Vec S
  | none => W none
  | some t => fun j => 2 * row L (fun s => bit (δ s a) t) j

def D (L : List S) (δ : S → A → S) (a : A) (i j : Option S) : Int :=
  matrix L δ a i j - W i j

def drive (L : List S) (δ : S → A → S) (a : A) (h : Vec S) (i : Option S) : Int :=
  dot L (W i) h + dot L (D L δ a i) h

def clip (v : Int) : Int := if 1 < v then 1 else if v < -1 then -1 else v

def step (L : List S) (δ : S → A → S) (h : Vec S) (a : A) (i : Option S) : Int :=
  clip (drive L δ a h i)

theorem drive_matrix (L : List S) (δ : S → A → S) (a : A) (h : Vec S) (i : Option S) :
    drive L δ a h i = dot L (matrix L δ a i) h := by
  unfold drive D
  rw [dot_sub]
  omega

omit [DecidableEq S] in
theorem sumZ_zero (L : List S) : sumZ L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons s t ih => change 0 + sumZ t _ = 0; omega

theorem drive_phi (L : List S) (nd : L.Nodup)
    (δ : S → A → S) (s : S) (hs : s ∈ L) (a : A) (i : Option S) :
    drive L δ a (phi s) i = 2 * phi (δ s a) i := by
  rw [drive_matrix]
  cases i with
  | none =>
    simp [matrix, W, dot, phi, sumZ_zero]
  | some t =>
    simp only [matrix, phi]
    rw [dot_twice, row_phi L nd _ s hs]
    by_cases h : δ s a = t <;> simp [bit, signBit, h]

theorem step_phi (L : List S) (nd : L.Nodup) (δ : S → A → S)
    (s : S) (hs : s ∈ L) (a : A) :
    step L δ (phi s) a = phi (δ s a) := by
  funext i
  unfold step
  rw [drive_phi L nd δ s hs]
  rcases bipolar (δ s a) i with h | h <;> rw [h] <;> decide

theorem run_phi (L : List S) (nd : L.Nodup) (all : ∀ s, s ∈ L)
    (δ : S → A → S) (s : S) (w : List A) :
    run (step L δ) (phi s) w = phi (run δ s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons a u ih =>
    rw [run_cons, run_cons, step_phi L nd δ s (all s) a]
    exact ih _

-- Integer numerator representation of additive error e/d, with |e| < d.
def clipNumerator (d x : Int) : Int := if d < x then d else if x < -d then -d else x

theorem rational_margin (L : List S) (nd : L.Nodup) (δ : S → A → S)
    (s : S) (hs : s ∈ L) (a : A) (i : Option S)
    (d e : Int) (_hd : 0 < d) (he : -d < e ∧ e < d) :
    clipNumerator d (d * drive L δ a (phi s) i + e) = d * phi (δ s a) i := by
  rw [drive_phi L nd δ s hs]
  rcases bipolar (δ s a) i with h | h <;> rw [h] <;>
    simp only [Int.mul_one, Int.mul_neg_one, Int.mul_neg, clipNumerator] <;>
    split <;> first | omega | (split <;> omega)

end Dynamics

-- Changing exactly one column of the transition table.
theorem sumZ_same (L : List S) (f g : S → Int) (eq : ∀ i, i ∈ L → f i = g i) :
    sumZ L f = sumZ L g := by
  induction L with
  | nil => rfl
  | cons s tail ih =>
    change f s + sumZ tail f = g s + sumZ tail g
    rw [eq s (by simp), ih (fun i hi => eq i (List.Mem.tail _ hi))]

theorem sumZ_diff_one (L : List S) (nd : L.Nodup) (s : S) (hs : s ∈ L)
    (f g : S → Int) (eq : ∀ i, i ≠ s → f i = g i) :
    sumZ L f - sumZ L g = f s - g s := by
  induction L with
  | nil => simp at hs
  | cons t tail ih =>
    obtain ⟨ht, hn⟩ := List.nodup_cons.mp nd
    change f t + sumZ tail f - (g t + sumZ tail g) = _
    rcases List.mem_cons.mp hs with heq | hmem
    · subst s
      have h := sumZ_same tail f g (fun i hi => eq i (fun e => ht (e ▸ hi)))
      omega
    · specialize ih hn hmem
      have h := eq t (fun e => ht (e.symm ▸ hmem))
      omega

section Update
variable [DecidableEq S]

def destinationDiff (q r : S) : Vec S
  | none => 0
  | some t => bit r t - bit q t

def source (s : S) : Vec S
  | none => 1
  | some t => bit t s

theorem delta_D (L : List S) (nd : L.Nodup) (s : S) (hs : s ∈ L)
    (δ δ' : S → A → S) (a : A) (same : ∀ i, i ≠ s → δ' i a = δ i a)
    (i j : Option S) :
    D L δ' a i j - D L δ a i j =
      2 * destinationDiff (δ s a) (δ' s a) i * source s j := by
  cases i with
  | none => simp [D, matrix, destinationDiff]
  | some t =>
    cases j with
    | none =>
      have hd := sumZ_diff_one L nd s hs (fun x => bit (δ' x a) t)
        (fun x => bit (δ x a) t) (fun x hx => congrArg (fun v => bit v t) (same x hx))
      dsimp only at hd
      simp only [D, matrix, row, destinationDiff, source, Int.mul_one]
      omega
    | some x =>
      by_cases he : x = s
      · subst x
        simp only [D, matrix, row, destinationDiff, source, show bit s s = 1 by simp [bit],
                   Int.mul_one]
        omega
      · simp [D, matrix, row, destinationDiff, source, same x he, bit, he]

-- Exact rank one means an outer product and at least one nonzero entry.
def rankOne (U : Option S → Option S → Int) : Prop :=
  (∃ u v : Vec S, ∀ i j, U i j = u i * v j) ∧ ∃ i j, U i j ≠ 0

theorem physical_rank_one (L : List S) (nd : L.Nodup) (s : S) (hs : s ∈ L)
    (δ δ' : S → A → S) (a : A) (same : ∀ i, i ≠ s → δ' i a = δ i a)
    (diff : δ' s a ≠ δ s a) :
    rankOne (fun i j => D L δ' a i j - D L δ a i j) := by
  refine ⟨⟨fun i => 2 * destinationDiff (δ s a) (δ' s a) i, source s,
            delta_D L nd s hs δ δ' a same⟩, ?_⟩
  refine ⟨some (δ s a), none, ?_⟩
  dsimp only
  rw [delta_D L nd s hs δ δ' a same]
  simp [destinationDiff, bit, source, diff]

end Update

def normSq (L : List S) (v : Vec S) := dot L v v

theorem square_nonneg (v : Int) : 0 ≤ v * v := by
  by_cases h : 0 ≤ v
  · exact Int.mul_nonneg h h
  · have hn : v ≤ 0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos hn hn

def signedSq (x : Int) := if 0 ≤ x then x*x else -(x*x)

-- Algebraic strict comparison of <w,h>/||w|| with <v,h>/||v||.
def unitCloser (L : List S) (w v h : Vec S) : Prop :=
  0 < normSq L w ∧ 0 < normSq L v ∧
  signedSq (dot L v h) * normSq L w < signedSq (dot L w h) * normSq L v

section Readout
variable [DecidableEq Y]

def readout (L : List S) (o : S → Y) (y : Y) :=
  row L (fun s => bit (o s) y)

theorem bits_nonneg (L : List S) (o : S → Y) (y : Y) :
    0 ≤ sumZ L (fun s => bit (o s) y) := by
  induction L with
  | nil => exact Int.le_refl _
  | cons s tail ih =>
    change 0 ≤ bit (o s) y + sumZ tail (fun t => bit (o t) y)
    have hb : 0 ≤ bit (o s) y := by by_cases h : o s = y <;> simp [bit, h]
    omega

theorem bit_square (i j : Y) : bit i j * bit i j = bit i j := by
  by_cases h : i = j <;> simp [bit, h]

theorem readout_nonzero (L : List S) (o : S → Y) (y : Y) :
    0 < normSq L (readout L o y) := by
  simp only [normSq, readout, dot, row, bit_square]
  let n := sumZ L (fun s => bit (o s) y)
  change 0 < (n - 1) * (n - 1) + n
  have hn : 0 ≤ n := bits_nonneg _ _ _
  by_cases hz : n = 0
  · rw [hz]; decide
  · have h := square_nonneg (n - 1)
    omega

variable [DecidableEq S]

theorem readout_phi (L : List S) (nd : L.Nodup) (o : S → Y) (s : S) (hs : s ∈ L)
    (y : Y) : dot L (readout L o y) (phi s) = if o s = y then 1 else -1 := by
  unfold readout
  rw [row_phi L nd _ s hs]
  by_cases h : o s = y <;> simp [bit, h]

theorem unique_winner (L : List S) (nd : L.Nodup) (o : S → Y)
    (s : S) (hs : s ∈ L) (y : Y) (diff : y ≠ o s) :
    unitCloser L (readout L o (o s)) (readout L o y) (phi s) := by
  have hp := readout_nonzero L o (o s)
  have hq := readout_nonzero L o y
  refine ⟨hp, hq, ?_⟩
  rw [readout_phi L nd _ s hs, readout_phi L nd _ s hs,
      if_neg (Ne.symm diff), if_pos rfl]
  rw [show signedSq (-1) = -1 by decide, show signedSq 1 = 1 by decide,
      Int.neg_one_mul, Int.one_mul]
  omega

/-- Theorem 1. A single explicit RC works simultaneously for every finite word. -/
theorem physical_realization (M : Machine A Y S) (L : List S)
    (nd : L.Nodup) (all : ∀ s, s ∈ L) :
    (nodes L).length = L.length + 1 ∧ (nodes L).Nodup ∧
    (∀ j, j ∈ nodes L) ∧
    ∀ w : List A, run (step L M.step) (phi M.root) w = phi (run M.step M.root w) ∧
      ∀ y : Y, y ≠ M.eval w →
        unitCloser L (readout L M.out (M.eval w)) (readout L M.out y)
          (run (step L M.step) (phi M.root) w) := by
  refine ⟨nodes_length L, nodes_nodup L nd, nodes_complete L all, ?_⟩
  intro w
  have h := run_phi L nd all M.step M.root w
  refine ⟨h, ?_⟩
  rw [h]
  exact unique_winner L nd M.out _ (all _)

end Readout

/-! Simplex face theorem. R stands for a type of nonnegative coefficients.
    It suffices that zero is neutral and that a sum can vanish only termwise.
    Multiplication by the entries of a one-hot vector means selection or zero. -/
namespace Simplex
variable {R J : Type} [Zero R] [OfNat R 1] [Add R]

structure Nonnegative (R : Type) [Zero R] [OfNat R 1] [Add R] : Prop where
  zero_add : ∀ x : R, 0 + x = x
  add_zero : ∀ x : R, x + 0 = x
  no_cancel : ∀ x y : R, x + y = 0 → x = 0 ∧ y = 0
  one_ne_zero : (1 : R) ≠ 0

def mass (L : List S) (w : S → R) : R := L.foldr (fun r z => w r + z) 0

omit [OfNat R 1] in
theorem mass_cons (s : S) (L : List S) (w : S → R) :
    mass (s :: L) w = w s + mass L w := rfl

variable (cone : Nonnegative R)
include cone

theorem vanishes (L : List S) (w : S → R) :
    mass L w = 0 ↔ ∀ s, s ∈ L → w s = 0 := by
  induction L with
  | nil => simp [mass]
  | cons s tail ih =>
    rw [mass_cons]
    constructor
    · intro h t ht
      obtain ⟨hs, ht'⟩ := cone.no_cancel _ _ h
      rcases List.mem_cons.mp ht with rfl | hmem
      · exact hs
      · exact ih.mp ht' t hmem
    · intro h
      have hs := h s (by simp)
      have ht := ih.mpr (fun t hm => h t (List.Mem.tail _ hm))
      rw [hs, ht, cone.zero_add]

variable [DecidableEq S]

theorem basis_coordinate (L : List S) (nd : L.Nodup) (w : S → R)
    (s : S) (hs : s ∈ L) :
    mass L (fun r => if r = s then w r else 0) = w s := by
  induction L with
  | nil => simp at hs
  | cons t tail ih =>
    rw [mass_cons]
    obtain ⟨ht, hn⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hs with heq | hmem
    · subst s
      have hzero : mass tail (fun r => if r = t then w r else 0) = 0 := by
        apply (vanishes cone _ _).mpr
        intro r hr
        have hm : r ≠ t := fun h => ht (h ▸ hr)
        exact if_neg hm
      rw [hzero, cone.add_zero]
      simp
    · have hne : t ≠ s := fun h => ht (h.symm ▸ hmem)
      rw [ih hn hmem, if_neg hne, cone.zero_add]

-- Finite convex combinations of e_s with s satisfying allowed.
def hull (L : List S) (allowed : S → Prop) (w : S → R) : Prop :=
  ∃ c : S → R, mass L c = 1 ∧ (∀ s, c s ≠ 0 → allowed s) ∧
      ∀ t : S, w t = mass L (fun s => if s = t then c s else 0)

def legal (allowed : S → Prop) (test : J → S → Y) (goal : J → Y) (s : S) : Prop :=
  allowed s ∧ ∀ j, test j s = goal j

variable [DecidableEq Y]

-- Coordinates of the equality B T_z w = e_y, one equation for each output label.
def feasible (L : List S) (allowed : S → Prop) (test : J → S → Y)
    (goal : J → Y) (w : S → R) : Prop :=
  mass L w = 1 ∧ (∀ s, w s ≠ 0 → allowed s) ∧
  ∀ j y, mass L (fun r => if test j r = y then w r else 0) =
    if goal j = y then 1 else 0

omit [DecidableEq S] in
theorem exact_support (L : List S) (all : ∀ s, s ∈ L)
    (allowed : S → Prop) (test : J → S → Y) (goal : J → Y) (w : S → R) :
    feasible L allowed test goal w ↔
      mass L w = 1 ∧ ∀ s, w s ≠ 0 → legal allowed test goal s := by
  constructor
  · rintro ⟨hw, ha, hit⟩
    refine ⟨hw, ?_⟩
    intro s hne
    refine ⟨ha s hne, ?_⟩
    intro j
    by_cases valid : test j s = goal j
    · exact valid
    · have wrong := hit j (test j s)
      rw [if_neg (Ne.symm valid)] at wrong
      have bad := (vanishes cone _ _).mp wrong s (all s)
      simp only [if_pos rfl] at bad
      exact False.elim (hne bad)
  · rintro ⟨hw, hl⟩
    refine ⟨hw, fun s hs => (hl s hs).1, ?_⟩
    intro j y
    by_cases wanted : goal j = y
    · rw [if_pos wanted, ← hw]
      apply congrArg (mass L)
      funext s
      by_cases h : w s = 0
      · simp [h]
      · rw [if_pos ((hl s h).2 j |>.trans wanted)]
    · rw [if_neg wanted]
      apply (vanishes cone _ _).mpr
      intro s _
      by_cases h : w s = 0
      · simp [h]
      · rw [if_neg (fun e => wanted (((hl s h).2 j).symm.trans e))]

theorem exact_hull (L : List S) (nd : L.Nodup) (all : ∀ s, s ∈ L)
    (allowed : S → Prop) (test : J → S → Y) (goal : J → Y) (w : S → R) :
    feasible L allowed test goal w ↔ hull L (legal allowed test goal) w := by
  rw [exact_support cone L all]
  constructor
  · rintro ⟨hw, hl⟩
    exact ⟨w, hw, hl, fun t => (basis_coordinate cone L nd w t (all t)).symm⟩
  · rintro ⟨c, hc, hl, eq⟩
    have same : w = c := funext (fun t => (eq t).trans (basis_coordinate cone L nd c t (all t)))
    rw [same]
    exact ⟨hc, hl⟩

theorem feasible_iff_legal (L : List S) (nd : L.Nodup) (all : ∀ s, s ∈ L)
    (allowed : S → Prop) (test : J → S → Y) (goal : J → Y) :
    (∃ w : S → R, feasible L allowed test goal w) ↔ ∃ s, legal allowed test goal s := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨one, supp⟩ := (exact_support cone L all allowed test goal w).mp hw
    by_cases h : ∃ s, legal allowed test goal s
    · exact h
    · have hz : mass L w = 0 := by
        apply (vanishes cone _ _).mpr
        intro s _
        by_cases h0 : w s = 0
        · exact h0
        · exact False.elim (h ⟨s, supp s h0⟩)
      exact False.elim (cone.one_ne_zero (one.symm.trans hz))
  · rintro ⟨s, hs⟩
    refine ⟨fun t => if t = s then 1 else 0, ?_⟩
    apply (exact_support cone L all _ _ _ _).mpr
    refine ⟨basis_coordinate cone L nd (fun _ => (1 : R)) s (all s), ?_⟩
    intro r h
    by_cases same : r = s
    · exact same.symm ▸ hs
    · exact False.elim (h (if_neg same))

/-- Lemma 3 for state responses to an arbitrary family of suffix tests. -/
theorem simplex_machine (M : Machine A Y S) (L : List S) (nd : L.Nodup)
    (all : ∀ s, s ∈ L) (allowed : S → Prop) (suffix : J → List A) (goal : J → Y)
    (w : S → R) :
    feasible L allowed (fun j s => M.resp s (suffix j)) goal w ↔
    hull L (fun s => allowed s ∧ ∀ j, M.resp s (suffix j) = goal j) w :=
  exact_hull cone L nd all allowed (fun j s => M.resp s (suffix j)) goal w

end Simplex

namespace Simplex
variable {J : Type}

/-- If every allowed destination fails, a list of at most one suffix test per
    destination already rules out every allowed destination. No order or
    finiteness assumption is imposed on the ambient family of tests. -/
theorem failure_certificate (allowed : List S) (test : J → S → Y) (goal : J → Y)
    (bad : ¬ ∃ s, legal (fun r => r ∈ allowed) test goal s) :
    ∃ tests : List J, tests.length ≤ allowed.length ∧
      ∀ s, s ∈ allowed → ∃ j, j ∈ tests ∧ test j s ≠ goal j := by
  induction allowed with
  | nil => exact ⟨[], Nat.le_refl _, by simp⟩
  | cons s tail ih =>
    have rest : ¬ ∃ r, legal (fun t => t ∈ tail) test goal r := by
      rintro ⟨r, hr, ok⟩
      exact bad ⟨r, List.Mem.tail _ hr, ok⟩
    obtain ⟨js, short, avoids⟩ := ih rest
    have fail : ∃ j, test j s ≠ goal j := by
      apply Classical.byContradiction
      intro hn
      apply bad
      refine ⟨s, List.Mem.head _, ?_⟩
      intro j
      exact Classical.byContradiction (fun h => hn ⟨j, h⟩)
    obtain ⟨j, hj⟩ := fail
    refine ⟨j :: js, Nat.succ_le_succ short, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact ⟨j, List.Mem.head _, hj⟩
    · obtain ⟨i, hi, wrong⟩ := avoids r hmem
      exact ⟨i, List.Mem.tail _ hi, wrong⟩

end Simplex

-- A physical no-input clock uses W alone. A symbol whose occurrence should
-- affect the computation can instead have its own input matrix.
theorem no_input [DecidableEq S] (L : List S) (nd : L.Nodup) (all : ∀ s, s ∈ L)
    (s : S) (i : Option S) : clip (dot L (W i) (phi s)) = phi s i := by
  have hw : dot L (W i) (phi s) = 2 * phi s i := by
    cases i with
    | none => simp [W, dot, phi, sumZ_zero]
    | some t =>
      have hz := sumZ_diff_one L nd t (all t) (fun j => W (some t) (some j) * phi s (some j))
        (fun _ => 0) (fun j hj => by simp [W, Ne.symm hj])
      simp only [sumZ_zero, Int.sub_zero] at hz
      unfold dot
      rw [hz]
      simp [W]
  rw [hw]
  rcases bipolar s i with h | h <;> rw [h] <;> decide

def scale (d : Int) (h : Vec S) : Vec S := fun i => d * h i

theorem sumZ_scale (L : List S) (f : S → Int) (d : Int) :
    sumZ L (fun s => d * f s) = d * sumZ L f := by
  induction L with
  | nil => exact (Int.mul_zero d).symm
  | cons s tail ih =>
    change d * f s + sumZ tail _ = d * (f s + sumZ tail f)
    rw [ih, Int.mul_add]

theorem move_scale (x d v : Int) : x * (d * v) = d * (x * v) := by
  rw [← Int.mul_assoc, Int.mul_comm x d, Int.mul_assoc]

theorem dot_scale (L : List S) (v h : Vec S) (d : Int) :
    dot L v (scale d h) = d * dot L v h := by
  unfold dot scale
  rw [move_scale]
  have hfun :
      (fun i => v (some i) * (d * h (some i))) =
      (fun i => d * (v (some i) * h (some i))) :=
    funext (fun _ => move_scale _ _ _)
  rw [hfun, sumZ_scale, Int.mul_add]

def noisyStep [DecidableEq S] (L : List S) (δ : S → A → S) (d : Int)
    (h : Vec S) (p : A × Vec S) (i : Option S) : Int :=
  clipNumerator d (drive L δ p.1 h i + p.2 i)

/-- The state records the numerator with common denominator d. Noise may vary
    independently across times and coordinates, subject to its strict bound. -/
theorem noisy_run [DecidableEq S] (L : List S) (nd : L.Nodup) (all : ∀ s, s ∈ L)
    (δ : S → A → S) (d : Int) (hd : 0 < d) (s : S)
    (w : List (A × Vec S)) (bound : ∀ p ∈ w, ∀ i, -d < p.2 i ∧ p.2 i < d) :
    run (noisyStep L δ d) (scale d (phi s)) w =
      scale d (phi (run δ s (w.map Prod.fst))) := by
  induction w generalizing s with
  | nil => rfl
  | cons p tail ih =>
    have step_eq : noisyStep L δ d (scale d (phi s)) p = scale d (phi (δ s p.1)) := by
      funext i
      unfold noisyStep
      rw [drive_matrix, dot_scale, ← drive_matrix]
      exact rational_margin L nd δ s (all s) _ _ _ _ hd (bound p (List.Mem.head _) i)
    rw [run_cons, step_eq, List.map_cons, run_cons]
    exact ih _ (fun q hq => bound q (List.Mem.tail _ hq))

end RC.Physical
