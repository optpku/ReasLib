/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ExposedFace
public import ReasLib.Optimization.LinearProgramming
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import ReasLib.Optimization.Constraints.ValidInequality.RowMultiplier
public import ReasLib.Optimization.LinearProgramming.ImplicitEquality
import ReasLib.Optimization.LinearProgramming.StrictFeasibility
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exposed faces defined by active rows

Making a set of rows of a finite matrix inequality system tight defines an
exposed face. Conversely, every nonempty exposed face is obtained this way:
the positive entries of a nonnegative multiplier for an attained valid
inequality identify the rows that must be tight.

Appending the negatives of the active rows presents the face as a new
inequality system. On a nonempty face there is a point that satisfies every
row that is not identically tight there with strict slack.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 3.8 and 3.10.
-/

open scoped BigOperators Matrix

public section

/-- The subset of `{x | A *ᵥ x ≤ b}` cut out by making every row in `I` active. -/
@[expose] def active_constraint_face {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (I : Set (Fin m)) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    (∀ i : Fin m, i ∈ I → (A *ᵥ x) i = b i) ∧
    (∀ i : Fin m, i ∉ I → (A *ᵥ x) i ≤ b i)}

/-- A point belongs to the face with active rows `I` exactly when the rows in `I` hold
at equality and all remaining rows satisfy their inequalities. -/
theorem mem_active_constraint_face_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {I : Set (Fin m)} {x : Fin n → ℝ} :
    x ∈ active_constraint_face A b I ↔
      (∀ i : Fin m, i ∈ I → (A *ᵥ x) i = b i) ∧
      (∀ i : Fin m, i ∉ I → (A *ᵥ x) i ≤ b i) := by
  -- This is exactly the defining predicate of `active_constraint_face`.
  rfl

/-- Every point of the active-constraint face is feasible for the system `A *ᵥ x ≤ b`. -/
lemma mem_polyhedron_of_mem_active_constraint_face
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {I : Set (Fin m)}
    {x : Fin n → ℝ} (hx : x ∈ active_constraint_face A b I) :
    x ∈ primal_feasible_region A b := by
  change A *ᵥ x ≤ b
  -- Split according to whether the row is prescribed to be active.
  rcases hx with ⟨hactive, hinactive⟩
  intro i
  by_cases hi : i ∈ I
  · exact le_of_eq (hactive i hi)
  · exact hinactive i hi

/-- Activating one row means staying feasible and forcing that row to hold at equality. -/
theorem active_constraint_face_singleton_eq
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (j : Fin m) :
    active_constraint_face A b ({j} : Set (Fin m)) =
      face_set (primal_feasible_region A b) (A j) (b j) := by
  ext x
  rw [mem_face_set_iff]
  constructor
  · intro hx
    refine ⟨mem_polyhedron_of_mem_active_constraint_face hx, ?_⟩
    simpa [Matrix.mulVec] using (mem_active_constraint_face_iff.mp hx).1 j (by simp)
  · rintro ⟨hxP, hxj⟩
    have hxP' : A *ᵥ x ≤ b := hxP
    refine (mem_active_constraint_face_iff).2 ?_
    constructor
    · intro i hi
      have hij : i = j := by simpa using hi
      simpa [hij, Matrix.mulVec] using hxj
    · intro i hi
      exact hxP' i

/-- For every set `I` of row indices, the feasible points of `A *ᵥ x ≤ b` at which the
rows in `I` are active form an exposed face. The section can be empty. -/
theorem active_constraint_face_isExposed
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Set (Fin m)) :
    IsExposed ℝ (primal_feasible_region A b) (active_constraint_face A b I) := by
  classical
  let s := I.toFinite.toFinset
  let c : Fin n → ℝ := s.sum (fun i ↦ A i)
  let δ : ℝ := s.sum b
  have hrow_sum (x : Fin n → ℝ) : c ⬝ᵥ x = s.sum (fun i ↦ (A *ᵥ x) i) :=
    sum_dotProduct s (fun i ↦ A i) x
  have hvalid : is_valid_inequality (primal_feasible_region A b) c δ := by
    apply is_valid_inequality_iff.mpr
    intro x hx
    rw [hrow_sum]
    exact Finset.sum_le_sum (fun i _ ↦ hx i)
  have hface_eq : active_constraint_face A b I = face_set (primal_feasible_region A b) c δ := by
    ext x
    rw [mem_face_set_iff, hrow_sum]
    constructor
    · intro hx
      refine ⟨mem_polyhedron_of_mem_active_constraint_face hx, ?_⟩
      exact Finset.sum_congr rfl (fun i hi ↦
        (mem_active_constraint_face_iff.mp hx).1 i (by simpa [s] using hi))
    · rintro ⟨hxP, hsum⟩
      have hactive : ∀ i ∈ s, (A *ᵥ x) i = b i :=
        (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hxP i)).mp hsum
      exact mem_active_constraint_face_iff.mpr
        ⟨fun i hi ↦ hactive i (by simpa [s] using hi), fun i _ ↦ hxP i⟩
  rw [hface_eq]
  exact isExposed_face_set_of_valid_inequality hvalid

/-- If `c ⬝ᵥ x ≤ δ` is valid on the primal feasible region and is attained there, it is a
nonnegative combination of the rows with exact right-hand side `u ⬝ᵥ b = δ`. -/
theorem exists_nonneg_multiplier_of_attained_valid_inequality
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (δ : ℝ)
    (hvalid : is_valid_inequality (primal_feasible_region A b) c δ)
    (hattained : (face_set (primal_feasible_region A b) c δ).Nonempty) :
    ∃ u : Fin m → ℝ, (∀ i : Fin m, 0 ≤ u i) ∧ u ᵥ* A = c ∧ u ⬝ᵥ b = δ := by
  obtain ⟨x₀, hx₀_face⟩ := hattained
  have hx₀_polyhedron : x₀ ∈ primal_feasible_region A b := (mem_face_set_iff.mp hx₀_face).1
  have hx₀_eq : c ⬝ᵥ x₀ = δ := (mem_face_set_iff.mp hx₀_face).2
  have hP_nonempty : (primal_feasible_region A b).Nonempty := ⟨x₀, hx₀_polyhedron⟩
  obtain ⟨u, hu_nonneg, hrow, hub_le⟩ :=
    (is_valid_inequality.iff_exists_nonneg_row_multiplier A b c δ hP_nonempty).mp hvalid
  have hδ_le : δ ≤ u ⬝ᵥ b := by
    -- Evaluate the multiplier certificate at a point where the valid inequality is tight.
    calc
      δ = c ⬝ᵥ x₀ := hx₀_eq.symm
      _ = (u ᵥ* A) ⬝ᵥ x₀ := by
        rw [← hrow]
      _ = u ⬝ᵥ (A *ᵥ x₀) := by
        rw [← Matrix.dotProduct_mulVec]
      _ ≤ u ⬝ᵥ b := by
        -- Nonnegative weights preserve the rowwise feasibility inequality `A *ᵥ x₀ ≤ b`.
        exact dotProduct_le_dotProduct_of_nonneg_left hx₀_polyhedron hu_nonneg
  have hδ_eq : u ⬝ᵥ b = δ := le_antisymm hub_le hδ_le
  refine ⟨u, ?_, hrow, hδ_eq⟩
  -- Convert the pointwise nonnegativity certificate into the theorem's explicit form.
  intro i
  exact hu_nonneg i

/-- If `u` is a nonnegative row multiplier with `u ᵥ* A = c` and `u ⬝ᵥ b = δ`, the
equality section of the primal feasible region for `c ⬝ᵥ x = δ` consists exactly of the
feasible points where every row with positive multiplier is active. -/
lemma mem_face_set_iff_mem_active_constraint_face_of_support
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ} {δ : ℝ}
    {u : Fin m → ℝ} (hu : ∀ i : Fin m, 0 ≤ u i) (hrow : u ᵥ* A = c) (hδ : u ⬝ᵥ b = δ)
    {x : Fin n → ℝ} :
    x ∈ face_set (primal_feasible_region A b) c δ ↔
      x ∈ active_constraint_face A b {i : Fin m | 0 < u i} := by
  rw [mem_face_set_iff]
  constructor
  · rintro ⟨hxP, hxEq⟩
    have hxP' : A *ᵥ x ≤ b := hxP
    refine (mem_active_constraint_face_iff).2 ?_
    constructor
    · intro i hi
      -- Equality of the weighted slacks forces every positive-weight row to be active.
      have hslack_dot_zero : u ⬝ᵥ (b - A *ᵥ x) = 0 := by
        calc
          u ⬝ᵥ (b - A *ᵥ x) = u ⬝ᵥ b - u ⬝ᵥ (A *ᵥ x) := by
            rw [dotProduct_sub]
          _ = δ - c ⬝ᵥ x := by
            rw [hδ, ← hrow, Matrix.dotProduct_mulVec]
          _ = 0 := by
            rw [hxEq, sub_self]
      have hterm_zero :
          ∀ i : Fin m, u i * (b i - (A *ᵥ x) i) = 0 := by
        have hsum_zero :
            ∑ i : Fin m, u i * (b i - (A *ᵥ x) i) = 0 := by
          simpa [dotProduct] using hslack_dot_zero
        have hzero_on_univ :
            ∀ i ∈ (Finset.univ : Finset (Fin m)), u i * (b i - (A *ᵥ x) i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg
            (fun i hiFin ↦ mul_nonneg (hu i) (sub_nonneg.mpr (hxP' i)))).1 hsum_zero
        intro i
        exact hzero_on_univ i (Finset.mem_univ i)
      have hslack_zero : b i - (A *ᵥ x) i = 0 := by
        exact (mul_eq_zero.mp (hterm_zero i)).resolve_left (ne_of_gt hi)
      exact (sub_eq_zero.mp hslack_zero).symm
    · intro i hi
      exact hxP' i
  · intro hx
    have hxP : x ∈ primal_feasible_region A b :=
      mem_polyhedron_of_mem_active_constraint_face hx
    refine (mem_face_set_iff).2 ⟨hxP, ?_⟩
    have hu_zero :
        ∀ i : Fin m, i ∉ ({i : Fin m | 0 < u i} : Set (Fin m)) → u i = 0 := by
      intro i hi
      exact le_antisymm (le_of_not_gt hi) (hu i)
    have hterm_eq :
        ∀ i : Fin m, u i * (A *ᵥ x) i = u i * b i := by
      intro i
      by_cases hi : 0 < u i
      · rw [(mem_active_constraint_face_iff.mp hx).1 i hi]
      · simp [hu_zero i hi]
    have hdot_eq : u ⬝ᵥ (A *ᵥ x) = u ⬝ᵥ b := by
      unfold dotProduct
      exact Finset.sum_congr rfl (fun i hi ↦ hterm_eq i)
    calc
      c ⬝ᵥ x = (u ᵥ* A) ⬝ᵥ x := by
        rw [hrow]
      _ = u ⬝ᵥ (A *ᵥ x) := by
        rw [← Matrix.dotProduct_mulVec]
      _ = u ⬝ᵥ b := hdot_eq
      _ = δ := hδ

/-- Every nonempty exposed face of the primal feasible region of `A *ᵥ x ≤ b` is the
active-constraint face for some subset of its defining rows. -/
theorem exists_eq_active_constraint_face_of_isExposed
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (F : Set (Fin n → ℝ))
    (hF_face : IsExposed ℝ (primal_feasible_region A b) F)
    (hF_nonempty : F.Nonempty) :
    ∃ I : Set (Fin m), F = active_constraint_face A b I := by
  obtain ⟨c, δ, hvalid, hF_section⟩ :=
    hF_face.exists_eq_face_set_of_nonempty hF_nonempty
  obtain ⟨u, hu, hrow, hδ⟩ :=
    exists_nonneg_multiplier_of_attained_valid_inequality A b c δ hvalid <| hF_section ▸ hF_nonempty
  refine ⟨{i : Fin m | 0 < u i}, ?_⟩
  ext x
  rw [hF_section, mem_face_set_iff_mem_active_constraint_face_of_support hu hrow hδ]

/-- The doubled row matrix retains the original rows of `A` and appends their negatives
on the active index set `I`, with zero rows at all other appended indices. -/
@[expose] noncomputable def activeConstraintFaceMatrix
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Set (Fin m)) :
    Matrix (Fin (m + m)) (Fin n) ℝ := by
  classical
  exact Matrix.of (Fin.append (fun i j ↦ A i j) (fun i j ↦ if i ∈ I then -A i j else 0))

/-- The doubled right-hand side retains `b` and appends its negation on the active index set `I`,
with zero entries at all other appended indices. -/
@[expose] noncomputable def activeConstraintFaceRhs {m : ℕ} (b : Fin m → ℝ) (I : Set (Fin m)) :
    Fin (m + m) → ℝ := by
  classical
  exact Fin.append b (fun i' ↦ if i' ∈ I then -b i' else 0)

/-- The first block of auxiliary rows is the original matrix. -/
lemma activeConstraintFaceMatrix_castAdd
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Set (Fin m)) (i : Fin m) :
    activeConstraintFaceMatrix A I (Fin.castAdd m i) = A i := by
  funext j
  simp [activeConstraintFaceMatrix]

/-- An appended auxiliary row indexed by `i ∈ I` is `-A i`. -/
lemma activeConstraintFaceMatrix_natAdd_of_mem
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Set (Fin m)) (i : Fin m) (hi : i ∈ I) :
    activeConstraintFaceMatrix A I (Fin.natAdd m i) = -A i := by
  ext j
  rw [activeConstraintFaceMatrix, Matrix.of_apply, Fin.append_right]
  simp [hi]

/-- An appended auxiliary row indexed by `i ∉ I` is the zero row. -/
lemma activeConstraintFaceMatrix_natAdd_of_not_mem
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Set (Fin m)) (i : Fin m) (hi : i ∉ I) :
    activeConstraintFaceMatrix A I (Fin.natAdd m i) = 0 := by
  ext j
  rw [activeConstraintFaceMatrix, Matrix.of_apply, Fin.append_right]
  simp [hi]

/-- An appended auxiliary row indexed by `i ∈ I` evaluates to the
negative of the original row under `mulVec`. -/
lemma activeConstraintFaceMatrix_mulVec_natAdd_of_mem
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Set (Fin m)) (x : Fin n → ℝ)
    (i : Fin m) (hi : i ∈ I) :
    (activeConstraintFaceMatrix A I *ᵥ x) (Fin.natAdd m i) = -((A *ᵥ x) i) := by
  rw [Matrix.mulVec, activeConstraintFaceMatrix_natAdd_of_mem A I i hi]
  exact neg_dotProduct (A i) x

/-- An appended auxiliary row indexed by `i ∉ I` evaluates to `0`
under `mulVec`. -/
lemma activeConstraintFaceMatrix_mulVec_natAdd_of_not_mem
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Set (Fin m)) (x : Fin n → ℝ)
    (i : Fin m) (hi : i ∉ I) :
    (activeConstraintFaceMatrix A I *ᵥ x) (Fin.natAdd m i) = 0 := by
  rw [Matrix.mulVec, activeConstraintFaceMatrix_natAdd_of_not_mem A I i hi]
  simp

/-- The first block of auxiliary right-hand sides is the original
vector `b`. -/
lemma activeConstraintFaceRhs_castAdd
    {m : ℕ} (b : Fin m → ℝ) (I : Set (Fin m)) (i : Fin m) :
    activeConstraintFaceRhs b I (Fin.castAdd m i) = b i := by
  simp [activeConstraintFaceRhs]

/-- An appended auxiliary right-hand side indexed by `i ∈ I` is
`-b i`. -/
lemma activeConstraintFaceRhs_natAdd_of_mem
    {m : ℕ} (b : Fin m → ℝ) (I : Set (Fin m)) (i : Fin m) (hi : i ∈ I) :
    activeConstraintFaceRhs b I (Fin.natAdd m i) = -b i := by
  rw [activeConstraintFaceRhs, Fin.append_right]
  simp [hi]

/-- An appended auxiliary right-hand side indexed by `i ∉ I` is `0`. -/
lemma activeConstraintFaceRhs_natAdd_of_not_mem
    {m : ℕ} (b : Fin m → ℝ) (I : Set (Fin m)) (i : Fin m) (hi : i ∉ I) :
    activeConstraintFaceRhs b I (Fin.natAdd m i) = 0 := by
  rw [activeConstraintFaceRhs, Fin.append_right]
  simp [hi]

/-- The auxiliary matrix system cuts out exactly the prescribed
active-constraint face. -/
lemma active_constraint_face_eq_polyhedronAux
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (I : Set (Fin m)) :
    active_constraint_face A b I =
      primal_feasible_region (activeConstraintFaceMatrix A I) (activeConstraintFaceRhs b I) := by
  ext x
  constructor
  · intro hx
    change activeConstraintFaceMatrix A I *ᵥ x ≤ activeConstraintFaceRhs b I
    intro p
    refine Fin.addCases ?_ ?_ p
    · intro i
      by_cases hi : i ∈ I
      · simpa [activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec] using
          le_of_eq ((mem_active_constraint_face_iff.mp hx).1 i hi)
      · simpa [activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec] using
          (mem_active_constraint_face_iff.mp hx).2 i hi
    · intro i
      by_cases hi : i ∈ I
      · have hi_eq : (A *ᵥ x) i = b i := (mem_active_constraint_face_iff.mp hx).1 i hi
        rw [activeConstraintFaceRhs_natAdd_of_mem b I i hi]
        rw [Matrix.mulVec, activeConstraintFaceMatrix_natAdd_of_mem A I i hi]
        have hneg_eq : (-A i) ⬝ᵥ x = -b i := by
          simpa [Matrix.mulVec, hi_eq]
        exact le_of_eq hneg_eq
      · rw [activeConstraintFaceRhs_natAdd_of_not_mem b I i hi]
        rw [Matrix.mulVec, activeConstraintFaceMatrix_natAdd_of_not_mem A I i hi]
        simp
  · intro hx
    refine (mem_active_constraint_face_iff).2 ?_
    constructor
    · intro i hi
      have hfalse : (A *ᵥ x) i ≤ b i := by
        simpa [activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec] using
          hx (Fin.castAdd m i)
      have htrue : b i ≤ (A *ᵥ x) i := by
        have htrue' := hx (Fin.natAdd m i)
        rw [activeConstraintFaceRhs_natAdd_of_mem b I i hi] at htrue'
        rw [activeConstraintFaceMatrix_mulVec_natAdd_of_mem A I x i hi] at htrue'
        have hneg : -((A *ᵥ x) i) ≤ -b i := htrue'
        linarith
      linarith
    · intro i hi
      simpa [activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec] using
        hx (Fin.castAdd m i)

/-- The auxiliary matrix has the same kernel as the original matrix,
because the added rows are either duplicates with a minus sign or trivial zero rows. -/
lemma activeConstraintFaceMatrix_mulVec_eq_zero_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Set (Fin m)) (r : Fin n → ℝ) :
    activeConstraintFaceMatrix A I *ᵥ r = 0 ↔ A *ᵥ r = 0 := by
  constructor
  · intro h
    ext i
    have hi := congrArg (fun v ↦ v (Fin.castAdd m i)) h
    simpa [activeConstraintFaceMatrix, Matrix.mulVec] using hi
  · intro h
    ext p
    refine Fin.addCases ?_ ?_ p
    · intro i
      simpa [activeConstraintFaceMatrix, Matrix.mulVec] using congrArg (fun v ↦ v i) h
    · intro i
      by_cases hi : i ∈ I
      · have hi_zero : (A *ᵥ r) i = 0 := by
          simpa using congrArg (fun v ↦ v i) h
        rw [Pi.zero_apply]
        rw [activeConstraintFaceMatrix_mulVec_natAdd_of_mem A I r i hi]
        have hneg_zero : -((A *ᵥ r) i) = 0 := by
          simpa using congrArg (fun t : ℝ ↦ -t) hi_zero
        exact hneg_zero
      · rw [Pi.zero_apply]
        rw [activeConstraintFaceMatrix_mulVec_natAdd_of_not_mem A I r i hi]

/-- A face of an active-constraint face is again an ambient
active-constraint face, obtained by activating more of the original rows. -/
lemma exists_ambient_activeConstraintFace_of_face_of_activeConstraintFace
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {I : Set (Fin m)}
    {G : Set (Fin n → ℝ)}
    (_hF_nonempty : (active_constraint_face A b I).Nonempty)
    (hG : IsExposed ℝ (active_constraint_face A b I) G)
    (hG_nonempty : G.Nonempty) :
    ∃ J : Set (Fin m), I ⊆ J ∧ G = active_constraint_face A b J := by
  let A' : Matrix (Fin (m + m)) (Fin n) ℝ := activeConstraintFaceMatrix A I
  let b' : Fin (m + m) → ℝ := activeConstraintFaceRhs b I
  have hG' : IsExposed ℝ (primal_feasible_region A' b') G := by
    simpa [A', b', active_constraint_face_eq_polyhedronAux] using hG
  obtain ⟨K, hK⟩ := exists_eq_active_constraint_face_of_isExposed A' b' G hG' hG_nonempty
  let J : Set (Fin m) := I ∪ {i : Fin m | Fin.castAdd m i ∈ K}
  refine ⟨J, Set.subset_union_left, ?_⟩
  ext x
  rw [hK, mem_active_constraint_face_iff, mem_active_constraint_face_iff]
  constructor
  · rintro ⟨hEq, hLe⟩
    constructor
    · intro i hiJ
      rw [Set.mem_union] at hiJ
      rcases hiJ with hiI | hiK
      · have hfalse_le : (A *ᵥ x) i ≤ b i := by
          by_cases hKfalse : Fin.castAdd m i ∈ K
          · have hEq' := hEq (Fin.castAdd m i) hKfalse
            simpa [A', b', activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec]
              using le_of_eq hEq'
          · simpa [A', b', activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec]
              using hLe (Fin.castAdd m i) hKfalse
        have htrue_le : b i ≤ (A *ᵥ x) i := by
          by_cases hKtrue : Fin.natAdd m i ∈ K
          · have hEq' := hEq (Fin.natAdd m i) hKtrue
            have hEq'' :
                (activeConstraintFaceMatrix A I *ᵥ x) (Fin.natAdd m i) =
                  activeConstraintFaceRhs b I (Fin.natAdd m i) := by
              simpa [A', b'] using hEq'
            have hneg_eq : -((A *ᵥ x) i) = -b i := by
              rw [activeConstraintFaceMatrix_mulVec_natAdd_of_mem A I x i hiI] at hEq''
              rw [activeConstraintFaceRhs_natAdd_of_mem b I i hiI] at hEq''
              exact hEq''
            linarith
          · have hineq := hLe (Fin.natAdd m i) hKtrue
            have hineq' :
                (activeConstraintFaceMatrix A I *ᵥ x) (Fin.natAdd m i) ≤
                  activeConstraintFaceRhs b I (Fin.natAdd m i) := by
              simpa [A', b'] using hineq
            have hneg_le : -((A *ᵥ x) i) ≤ -b i := by
              rw [activeConstraintFaceMatrix_mulVec_natAdd_of_mem A I x i hiI] at hineq'
              rw [activeConstraintFaceRhs_natAdd_of_mem b I i hiI] at hineq'
              exact hineq'
            linarith
        linarith
      · have hEq' := hEq (Fin.castAdd m i) hiK
        simpa [A', b', activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec]
          using hEq'
    · intro i hiJ
      have hiI : i ∉ I := by
        intro hiI
        rw [Set.mem_union] at hiJ
        exact hiJ (Or.inl hiI)
      have hiK : Fin.castAdd m i ∉ K := by
        intro hiK
        rw [Set.mem_union] at hiJ
        exact hiJ (Or.inr hiK)
      simpa [A', b', activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec] using
        hLe (Fin.castAdd m i) hiK
  · rintro ⟨hEq, hLe⟩
    constructor
    · rw [Fin.forall_fin_add]
      constructor
      · intro i hpK
        have hiJ : i ∈ J := by
          rw [Set.mem_union]
          exact Or.inr hpK
        simpa [A', b', activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec] using
          hEq i hiJ
      · intro i hpK
        by_cases hiI : i ∈ I
        · have hiJ : i ∈ J := Set.mem_union_left _ hiI
          have hEq' : (A *ᵥ x) i = b i := hEq i hiJ
          have hneg_eq : -((A *ᵥ x) i) = -b i := by
            simpa using congrArg (fun t : ℝ ↦ -t) hEq'
          have haux_eq :
              (activeConstraintFaceMatrix A I *ᵥ x) (Fin.natAdd m i) =
                activeConstraintFaceRhs b I (Fin.natAdd m i) := by
            rw [activeConstraintFaceMatrix_mulVec_natAdd_of_mem A I x i hiI]
            rw [activeConstraintFaceRhs_natAdd_of_mem b I i hiI]
            exact hneg_eq
          simpa [A', b'] using haux_eq
        · have haux_eq :
              (activeConstraintFaceMatrix A I *ᵥ x) (Fin.natAdd m i) =
                activeConstraintFaceRhs b I (Fin.natAdd m i) := by
            rw [activeConstraintFaceMatrix_mulVec_natAdd_of_not_mem A I x i hiI]
            rw [activeConstraintFaceRhs_natAdd_of_not_mem b I i hiI]
          simpa [A', b'] using haux_eq
    · rw [Fin.forall_fin_add]
      constructor
      · intro i hpK
        by_cases hiJ : i ∈ J
        · simpa [A', b', activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec] using
            le_of_eq (hEq i hiJ)
        · simpa [A', b', activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec] using
            hLe i hiJ
      · intro i hpK
        by_cases hiI : i ∈ I
        · have hiJ : i ∈ J := Set.mem_union_left _ hiI
          have hEq' : (A *ᵥ x) i = b i := hEq i hiJ
          have hneg_eq : -((A *ᵥ x) i) = -b i := by
            simpa using congrArg (fun t : ℝ ↦ -t) hEq'
          have haux_le :
              (activeConstraintFaceMatrix A I *ᵥ x) (Fin.natAdd m i) ≤
                activeConstraintFaceRhs b I (Fin.natAdd m i) := by
            rw [activeConstraintFaceMatrix_mulVec_natAdd_of_mem A I x i hiI]
            rw [activeConstraintFaceRhs_natAdd_of_mem b I i hiI]
            exact le_of_eq hneg_eq
          simpa [A', b'] using haux_le
        · have haux_le :
              (activeConstraintFaceMatrix A I *ᵥ x) (Fin.natAdd m i) ≤
                activeConstraintFaceRhs b I (Fin.natAdd m i) := by
            rw [activeConstraintFaceMatrix_mulVec_natAdd_of_not_mem A I x i hiI]
            rw [activeConstraintFaceRhs_natAdd_of_not_mem b I i hiI]
          simpa [A', b'] using haux_le

variable {m n : ℕ}

/-- If every activated row is already an implicit equality, then the
corresponding active-constraint face is the whole polyhedron. -/
lemma MatrixPolyhedron.activeConstraintFace_eq_polyhedron_of_forall_implicit
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Set (Fin m))
    (hI :
      ∀ i : Fin m, i ∈ I → is_implicit_equality A b i) :
    active_constraint_face A b I = primal_feasible_region A b := by
  ext x
  constructor
  · intro hx
    -- Every active-constraint point is feasible for the ambient polyhedron.
    exact mem_polyhedron_of_mem_active_constraint_face hx
  · intro hx
    -- Implicit rows contribute no extra restriction beyond feasibility.
    refine (mem_active_constraint_face_iff).2 ?_
    constructor
    · intro i hi
      exact hI i hi hx
    · intro i _hi
      exact hx i

/-- An equality valid on a nonempty finite real feasible region has a nonnegative row
multiplier supported on the implicit equalities. -/
lemma MatrixPolyhedron.implicitMultiplier_of_eq_on_polyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (δ : ℝ)
    (hP_nonempty : (primal_feasible_region A b).Nonempty)
    (heq :
      ∀ {x : Fin n → ℝ}, x ∈ primal_feasible_region A b → c ⬝ᵥ x = δ) :
    ∃ uImp : Fin m → ℝ,
      (∀ r : Fin m, 0 ≤ uImp r) ∧
        (∀ r : Fin m, ¬ is_implicit_equality A b r → uImp r = 0) ∧
          uImp ᵥ* A = c ∧
          uImp ⬝ᵥ b = δ := by
  let P : Set (Fin n → ℝ) := primal_feasible_region A b
  have hvalid : is_valid_inequality P c δ := by
    rw [is_valid_inequality_iff]
    intro x hx
    exact le_of_eq (heq hx)
  have hattained : (face_set P c δ).Nonempty := by
    rcases hP_nonempty with ⟨x, hxP⟩
    exact ⟨x, (mem_face_set_iff).2 ⟨hxP, heq hxP⟩⟩
  obtain ⟨uImp, hu_nonneg, hrow, hδ⟩ :=
    exists_nonneg_multiplier_of_attained_valid_inequality A b c δ hvalid hattained
  refine ⟨uImp, hu_nonneg, ?_, hrow, hδ⟩
  intro r hr_not_implicit
  by_cases hr_pos : 0 < uImp r
  · have hr_implicit : is_implicit_equality A b r := by
      intro x hxP
      have hxFace : x ∈ face_set P c δ := (mem_face_set_iff).2 ⟨hxP, heq hxP⟩
      have hxSupport :
          x ∈ active_constraint_face A b {s : Fin m | 0 < uImp s} :=
        (mem_face_set_iff_mem_active_constraint_face_of_support hu_nonneg hrow hδ).1 hxFace
      exact (mem_active_constraint_face_iff.mp hxSupport).1 r hr_pos
    exact False.elim (hr_not_implicit hr_implicit)
  · linarith [hu_nonneg r]

/-- If a row is not universally active on an active-constraint
description of `F`, then some point of `F` is strict on that row. -/
private lemma exists_strict_point_of_not_universally_active_row
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (F : Set (Fin n → ℝ))
    (I : Set (Fin m))
    (j : Fin m)
    (hF_eq : F = active_constraint_face A b I)
    (hj_not_universal : ¬ ∀ y ∈ F, (A *ᵥ y) j = b j) :
    ∃ y ∈ F, (A *ᵥ y) j < b j := by
  by_contra hno
  have hno' : ∀ y ∈ F, ¬ (A *ᵥ y) j < b j := by
    intro y hyF hy_lt
    exact hno ⟨y, hyF, hy_lt⟩
  have hj_universal : ∀ y ∈ F, (A *ᵥ y) j = b j := by
    intro y hyF
    have hy_face : y ∈ active_constraint_face A b I := by
      simpa [hF_eq] using hyF
    by_cases hjI : j ∈ I
    · -- Active rows are equalities by definition of `active_constraint_face`.
      exact (mem_active_constraint_face_iff.mp hy_face).1 j hjI
    · -- On inactive rows, feasibility plus the absence of strict witnesses forces equality.
      have hy_le : (A *ᵥ y) j ≤ b j :=
        (mem_active_constraint_face_iff.mp hy_face).2 j hjI
      exact le_antisymm hy_le (le_of_not_gt (hno' y hyF))
  exact hj_not_universal hj_universal

/-- Inserting a row that is not universally active on an active-constraint face cuts out
a strict subset of that face. -/
lemma active_constraint_face_insert_ssubset_of_not_universally_active
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (F : Set (Fin n → ℝ))
    (I : Set (Fin m))
    (j : Fin m)
    (hF_eq : F = active_constraint_face A b I)
    (hj_not_universal : ¬ ∀ y ∈ F, (A *ᵥ y) j = b j) :
    active_constraint_face A b (insert j I) ⊂ F := by
  refine Set.ssubset_iff_subset_ne.mpr ?_
  constructor
  · intro x hx
    have hx_face : x ∈ active_constraint_face A b I := by
      rcases mem_active_constraint_face_iff.mp hx with ⟨hEq, hLe⟩
      refine (mem_active_constraint_face_iff).2 ?_
      constructor
      · intro i hiI
        exact hEq i (by simp [hiI])
      · intro i hiI
        by_cases hij : i = j
        · exact le_of_eq (hEq i (by simp [hij]))
        · have hi_insert : i ∉ insert j I := by
            simp [hiI, hij]
          exact hLe i hi_insert
    simpa [hF_eq] using hx_face
  · rcases
      exists_strict_point_of_not_universally_active_row
        A b F I j hF_eq hj_not_universal with ⟨y, hyF, hy_lt⟩
    intro hEq
    have hy_insert : y ∈ active_constraint_face A b (insert j I) := by
      simpa [hEq] using hyF
    have hy_eq : (A *ᵥ y) j = b j :=
      (mem_active_constraint_face_iff.mp hy_insert).1 j (by simp)
    exact (ne_of_lt hy_lt) hy_eq

/-- In a nonempty active-constraint face, a finite family of rows that are not universally
active admits one common point that is strict on all of them. -/
lemma exists_strict_point_on_finset_of_active_constraint_face
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (F : Set (Fin n → ℝ))
    (I : Set (Fin m))
    (J : Finset (Fin m))
    (hF_nonempty : F.Nonempty)
    (hF_eq : F = active_constraint_face A b I)
    (hJ : ∀ j ∈ J, ¬ ∀ y ∈ F, (A *ᵥ y) j = b j) :
    ∃ y ∈ F, ∀ j ∈ J, (A *ᵥ y) j < b j := by
  classical
  let A' : Matrix (Fin (m + m)) (Fin n) ℝ := activeConstraintFaceMatrix A I
  let b' : Fin (m + m) → ℝ := activeConstraintFaceRhs b I
  let JAux : Finset (Fin (m + m)) := J.image (Fin.castAdd m)
  have hAux_nonempty : (primal_feasible_region A' b').Nonempty := by
    obtain ⟨x, hxF⟩ := hF_nonempty
    refine ⟨x, ?_⟩
    simpa [A', b', hF_eq, active_constraint_face_eq_polyhedronAux] using hxF
  have hAux_strict :
      ∀ j' ∈ JAux, ∃ x ∈ primal_feasible_region A' b', (A' *ᵥ x) j' < b' j' := by
    intro j' hj'
    rcases Finset.mem_image.mp hj' with ⟨j, hjJ, rfl⟩
    rcases
        exists_strict_point_of_not_universally_active_row
          A b F I j hF_eq (hJ j hjJ) with
      ⟨x, hxF, hx_strict⟩
    refine ⟨x, ?_, ?_⟩
    · -- The strict witness for the original face is also feasible for its auxiliary polyhedron.
      simpa [A', b', hF_eq, active_constraint_face_eq_polyhedronAux] using hxF
    · -- The copied upper-half auxiliary row is exactly the original row `j`.
      simpa [A', b', Matrix.mulVec, activeConstraintFaceMatrix_castAdd,
        activeConstraintFaceRhs_castAdd] using hx_strict
  rcases exists_mem_polyhedron_le_set_strict_on_finset A' b' JAux hAux_nonempty hAux_strict with
    ⟨y0, hy0Aux, hy0_strict⟩
  refine ⟨y0, ?_, ?_⟩
  · -- Transport the auxiliary witness back to the original active-constraint face.
    simpa [A', b', hF_eq, active_constraint_face_eq_polyhedronAux] using hy0Aux
  · intro j hjJ
    have hjAux : Fin.castAdd m j ∈ JAux := Finset.mem_image.mpr ⟨j, hjJ, rfl⟩
    -- Reading the strict auxiliary inequality on the copied row recovers the original row.
    simpa [A', b', Matrix.mulVec, activeConstraintFaceMatrix_castAdd,
      activeConstraintFaceRhs_castAdd] using hy0_strict (Fin.castAdd m j) hjAux

/-- A nonempty active-constraint face contains one point that is strict
on every row that is not universally active on that face. -/
lemma exists_strict_point_on_all_nonuniversal_rows
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (F : Set (Fin n → ℝ))
    (I : Set (Fin m))
    (hF_nonempty : F.Nonempty)
    (hF_eq : F = active_constraint_face A b I) :
    ∃ y0 ∈ F, ∀ j : Fin m,
      j ∉ {i : Fin m | ∀ y ∈ F, (A *ᵥ y) i = b i} → (A *ᵥ y0) j < b j := by
  classical
  let J : Finset (Fin m) := Finset.univ.filter (fun j ↦ ¬ ∀ y ∈ F, (A *ᵥ y) j = b j)
  have hJ : ∀ j ∈ J, ¬ ∀ y ∈ F, (A *ᵥ y) j = b j := by
    intro j hjJ
    simpa [J] using hjJ
  rcases
      exists_strict_point_on_finset_of_active_constraint_face
        A b F I J hF_nonempty hF_eq hJ with
    ⟨y0, hy0F, hy0_strict⟩
  refine ⟨y0, hy0F, ?_⟩
  intro j hj_not_universal
  have hj_not_all : ¬ ∀ y ∈ F, (A *ᵥ y) j = b j := by
    simpa using hj_not_universal
  have hjJ : j ∈ J := by
    refine Finset.mem_filter.mpr ?_
    exact ⟨by simp, hj_not_all⟩
  -- The finite strictness witness specializes to each non-universally-active row.
  exact hy0_strict j hjJ

/-- From a point strict on every non-universal row of an active-constraint face, a small
backward step away from any other point of the face stays in the face. -/
private lemma exists_backward_step_mem_active_constraint_face_of_strict_point
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (F : Set (Fin n → ℝ))
    (I0 U : Set (Fin m))
    (hF_eq : F = active_constraint_face A b I0)
    (hU_def : U = {i : Fin m | ∀ y ∈ F, (A *ᵥ y) i = b i})
    {x y : Fin n → ℝ}
    (hxF : x ∈ F)
    (hyF : y ∈ F)
    (hx_strict : ∀ j : Fin m, j ∉ U → (A *ᵥ x) j < b j) :
    ∃ ε : ℝ, 0 < ε ∧ x - ε • (y - x) ∈ F := by
  classical
  let V : Finset (Fin m) :=
    Finset.univ.filter (fun r : Fin m ↦ r ∉ U ∧ (A *ᵥ y) r < (A *ᵥ x) r)
  have hx_face : x ∈ active_constraint_face A b I0 := by
    simpa [hF_eq] using hxF
  have hy_face : y ∈ active_constraint_face A b I0 := by
    simpa [hF_eq] using hyF
  have hI0_subset_U : I0 ⊆ U := by
    intro i hiI
    have hi_universal : ∀ z ∈ F, (A *ᵥ z) i = b i := by
      intro z hzF
      have hz_face : z ∈ active_constraint_face A b I0 := by
        simpa [hF_eq] using hzF
      exact (mem_active_constraint_face_iff.mp hz_face).1 i hiI
    simpa [hU_def] using hi_universal
  have hx_eq_U (i : Fin m) (hiU : i ∈ U) : (A *ᵥ x) i = b i := by
    have hi_universal : ∀ z ∈ F, (A *ᵥ z) i = b i := by
      simpa [hU_def] using hiU
    exact hi_universal x hxF
  have hy_eq_U (i : Fin m) (hiU : i ∈ U) : (A *ᵥ y) i = b i := by
    have hi_universal : ∀ z ∈ F, (A *ᵥ z) i = b i := by
      simpa [hU_def] using hiU
    exact hi_universal y hyF
  by_cases hV : V.Nonempty
  · let τ : Fin m → ℝ := fun r ↦ (b r - (A *ᵥ x) r) / ((A *ᵥ x) r - (A *ᵥ y) r)
    obtain ⟨j, hjV, hjmin⟩ := V.exists_min_image τ hV
    let ε : ℝ := τ j / 2
    have hj_notU : j ∉ U := (Finset.mem_filter.mp hjV).2.1
    have hj_lt : (A *ᵥ y) j < (A *ᵥ x) j := (Finset.mem_filter.mp hjV).2.2
    have hnum_pos : 0 < b j - (A *ᵥ x) j := by
      linarith [hx_strict j hj_notU]
    have hden_pos : 0 < (A *ᵥ x) j - (A *ᵥ y) j := by
      linarith
    have hε_pos : 0 < ε := by
      dsimp [ε, τ]
      positivity
    have hw_row (i : Fin m) :
        (A *ᵥ (x - ε • (y - x))) i =
          (A *ᵥ x) i + ε * ((A *ᵥ x) i - (A *ᵥ y) i) := by
      -- Expand the backward step rowwise so each row can be handled by one scalar inequality.
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub]
      simp [Pi.sub_apply]
      ring
    have hε_le (i : Fin m) (hiV : i ∈ V) : ε ≤ τ i := by
      have hmin : τ j ≤ τ i := hjmin i hiV
      have hτ_nonneg : 0 ≤ τ j := le_of_lt <| by
        have hi_notU : i ∉ U := (Finset.mem_filter.mp hiV).2.1
        have hi_lt : (A *ᵥ y) i < (A *ᵥ x) i := (Finset.mem_filter.mp hiV).2.2
        have hnum_pos_i : 0 < b i - (A *ᵥ x) i := by
          linarith [hx_strict i hi_notU]
        have hden_pos_i : 0 < (A *ᵥ x) i - (A *ᵥ y) i := by
          linarith
        dsimp [τ]
        positivity
      dsimp [ε]
      nlinarith
    refine ⟨ε, hε_pos, ?_⟩
    have hw_face : x - ε • (y - x) ∈ active_constraint_face A b I0 := by
      refine (mem_active_constraint_face_iff).2 ?_
      constructor
      · intro i hiI
        have hiU : i ∈ U := hI0_subset_U hiI
        have hx_eq : (A *ᵥ x) i = b i := (mem_active_constraint_face_iff.mp hx_face).1 i hiI
        have hy_eq : (A *ᵥ y) i = b i := (mem_active_constraint_face_iff.mp hy_face).1 i hiI
        rw [hw_row i, hx_eq, hy_eq]
        ring
      · intro i hiI
        by_cases hiU : i ∈ U
        · have hx_eq : (A *ᵥ x) i = b i := hx_eq_U i hiU
          have hy_eq : (A *ᵥ y) i = b i := hy_eq_U i hiU
          rw [hw_row i, hx_eq, hy_eq]
          ring_nf
          linarith
        · by_cases hiV : i ∈ V
          · have hi_lt : (A *ᵥ y) i < (A *ᵥ x) i := (Finset.mem_filter.mp hiV).2.2
            have hden_pos_i : 0 < (A *ᵥ x) i - (A *ᵥ y) i := by
              linarith
            have hmul :
                ε * ((A *ᵥ x) i - (A *ᵥ y) i) ≤ b i - (A *ᵥ x) i := by
              exact (le_div_iff₀ hden_pos_i).mp (hε_le i hiV)
            rw [hw_row i]
            linarith
          · have hnot_lt : ¬ (A *ᵥ y) i < (A *ᵥ x) i := by
              intro hi_lt
              exact hiV (Finset.mem_filter.mpr ⟨by simp, hiU, hi_lt⟩)
            have hxy_le : (A *ᵥ x) i ≤ (A *ᵥ y) i := le_of_not_gt hnot_lt
            rw [hw_row i]
            nlinarith [hxy_le, hx_strict i hiU, le_of_lt hε_pos]
    simpa [hF_eq] using hw_face
  · refine ⟨1, by norm_num, ?_⟩
    have hw_row (i : Fin m) :
        (A *ᵥ (x - (1 : ℝ) • (y - x))) i =
          2 * (A *ᵥ x) i - (A *ᵥ y) i := by
      -- The unit backward step is the simplest point to test once every problematic row is absent.
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub]
      simp [Pi.sub_apply]
      ring
    have hw_face : x - (1 : ℝ) • (y - x) ∈ active_constraint_face A b I0 := by
      refine (mem_active_constraint_face_iff).2 ?_
      constructor
      · intro i hiI
        have hx_eq : (A *ᵥ x) i = b i := (mem_active_constraint_face_iff.mp hx_face).1 i hiI
        have hy_eq : (A *ᵥ y) i = b i := (mem_active_constraint_face_iff.mp hy_face).1 i hiI
        rw [hw_row i, hx_eq, hy_eq]
        ring
      · intro i hiI
        by_cases hiU : i ∈ U
        · have hx_eq : (A *ᵥ x) i = b i := hx_eq_U i hiU
          have hy_eq : (A *ᵥ y) i = b i := hy_eq_U i hiU
          rw [hw_row i, hx_eq, hy_eq]
          linarith
        -- With no decreasing non-universal row, the unit backward step cannot increase any slack.
        · have hnot_lt : ¬ (A *ᵥ y) i < (A *ᵥ x) i := by
            intro hi_lt
            exact hV ⟨i, Finset.mem_filter.mpr ⟨by simp, hiU, hi_lt⟩⟩
          have hxy_le : (A *ᵥ x) i ≤ (A *ᵥ y) i := le_of_not_gt hnot_lt
          rw [hw_row i]
          linarith [hx_strict i hiU]
    simpa [hF_eq] using hw_face

/-- If an extreme subset of an active-constraint face contains a point
that is strict on every non-universal row, then that extreme subset already equals the whole
active-constraint face. -/
lemma active_constraint_face_subset_of_extreme_mem_strict_point
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (F H : Set (Fin n → ℝ))
    (I0 U : Set (Fin m))
    (hF_eq : F = active_constraint_face A b I0)
    (hU_def : U = {i : Fin m | ∀ y ∈ F, (A *ᵥ y) i = b i})
    (hH_extreme : IsExtreme ℝ F H)
    {x : Fin n → ℝ}
    (hxH : x ∈ H)
    (hx_strict : ∀ j : Fin m, j ∉ U → (A *ᵥ x) j < b j) :
    F ⊆ H := by
  intro y hyF
  have hxF : x ∈ F := hH_extreme.subset hxH
  rcases
      exists_backward_step_mem_active_constraint_face_of_strict_point
        A b F I0 U hF_eq hU_def hxF hyF hx_strict with
    ⟨ε, hε_pos, hwF⟩
  have hx_open :
      x ∈ openSegment ℝ (x - ε • (y - x)) y := by
    -- Writing `x` as a strict convex combination of the backward step and `y` lets extremality
    -- recover `y` from the known point `x ∈ H`.
    refine (mem_openSegment_iff_div).2 ?_
    refine ⟨1, ε, by norm_num, hε_pos, ?_⟩
    ext i
    have hε_ne : (1 + ε : ℝ) ≠ 0 := by linarith
    simp [sub_eq_add_neg]
    field_simp [hε_ne]
    ring
  exact hH_extreme.right_mem_of_mem_openSegment hwF hyF hxH hx_open

namespace RationalMatrixPolyhedron

variable {m n : ℕ}

/-- The row indices of `A x ≤ b` that are tight at every point of `F` after casting to `ℝ`. -/
@[expose] def activeRowIndices
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (F : Set (Fin n → ℝ)) : Set (Fin m) :=
  {i | ∀ ⦃x : Fin n → ℝ⦄, x ∈ F → ((A.map (Rat.castHom ℝ)) *ᵥ x) i = (b i : ℝ)}

/-- The active rows of the rational system `A x ≤ b` along `F`, viewed as a rational family
indexed by the active inequalities. -/
@[expose] def activeRows
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (F : Set (Fin n → ℝ)) :
    activeRowIndices A b F → Fin n → ℚ :=
  fun i ↦ A i.1

/-- An index belongs to the active-row set exactly when its inequality is tight throughout `F`. -/
theorem mem_activeRowIndices_iff
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {F : Set (Fin n → ℝ)}
    {i : Fin m} :
    i ∈ activeRowIndices A b F ↔
      ∀ ⦃x : Fin n → ℝ⦄, x ∈ F → (A.map (Rat.castHom ℝ) *ᵥ x) i = (b i : ℝ) :=
  Iff.rfl

/-- Each row of the active-row matrix is the corresponding row of the rational matrix `A`. -/
theorem activeRows_apply
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (F : Set (Fin n → ℝ))
    (i : activeRowIndices A b F) (j : Fin n) :
    activeRows A b F i j = A i.1 j :=
  rfl

/-- At each point of `F`, the active-row matrix evaluates to the restriction of the
right-hand side after casting to `ℝ`. -/
theorem activeRows_mulVec_eq
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (F : Set (Fin n → ℝ))
    {xStar : Fin n → ℝ} (hxStarF : xStar ∈ F) :
    (Matrix.map (activeRows A b F) (Rat.castHom ℝ)) *ᵥ xStar =
      (fun i : activeRowIndices A b F ↦ (b i.1 : ℝ)) := by
  ext i
  exact mem_activeRowIndices_iff.mp i.property hxStarF

/-- The active row set on any set is unchanged by uniform positive
scaling of the whole system. -/
lemma activeRowIndices_pnat_inv_smul_eq
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (F : Set (Fin n → ℝ)) (k : ℕ+) :
    activeRowIndices (((k : ℚ)⁻¹) • A) (((k : ℚ)⁻¹) • b) F =
      activeRowIndices A b F := by
  ext i
  simp only [mem_activeRowIndices_iff]
  constructor
  · intro hi x hxF
    -- Rewrite the scaled active-row equality and cancel the common positive factor.
    have hix := hi hxF
    rw [pnat_inv_smul_mulVec_apply, pnat_inv_smul_rhs_apply] at hix
    have hk_ne : (((k : ℚ)⁻¹ : ℝ)) ≠ 0 := by positivity
    exact mul_left_cancel₀ hk_ne hix
  · intro hi x hxF
    -- The same normalization works in the reverse direction.
    have hix := hi hxF
    rw [pnat_inv_smul_mulVec_apply, pnat_inv_smul_rhs_apply]
    rw [hix]

end RationalMatrixPolyhedron
