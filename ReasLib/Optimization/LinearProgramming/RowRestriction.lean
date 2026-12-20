/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.EquivFin
public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import ReasLib.Optimization.LinearProgramming
public import ReasLib.Optimization.LinearProgramming.ImplicitEquality
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Row restriction and irredundancy

Restricting a matrix and right-hand side to a chosen set of rows gives the
polyhedron defined by just those inequalities. Multipliers on the selected
rows can be extended by zero to recover the same linear combinations in
the original row space.

A row is irredundant when deleting it strictly enlarges the feasible set.
Every finite system has an equivalent presentation in which each row
that is not an implicit equality is irredundant. The construction keeps
the original dimensions by replacing discarded rows with `0 ≤ 0`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 3.9.
-/

public section

open scoped Matrix

namespace Matrix

variable {m n : ℕ}

/-- The restricted matrix obtained from `A` by keeping only the rows indexed by `B`. -/
abbrev rowSubmatrix
    (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Finset (Fin m)) :
    Matrix {i // i ∈ B} (Fin n) ℝ :=
  A.submatrix Subtype.val id

/-- The restricted right-hand side obtained from `b` by keeping only the entries indexed by
`B`. -/
abbrev rowSubvector
    (b : Fin m → ℝ)
    (B : Finset (Fin m)) :
    {i // i ∈ B} → ℝ :=
  b ∘ Subtype.val

/-- Extending coefficients on the selected rows `B` by zero preserves their left matrix product. -/
theorem vecMul_zeroExtend_eq_rowSubmatrix
    (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Finset (Fin m))
    (v : {i // i ∈ B} → ℝ) :
    (fun i : Fin m ↦ if hi : i ∈ B then v ⟨i, hi⟩ else 0) ᵥ* A =
      v ᵥ* rowSubmatrix A B := by
  -- Expand the ambient sum, discard the zero coefficients, and identify the attached sum.
  ext j
  simp only [Matrix.vecMul, dotProduct, rowSubmatrix, Matrix.submatrix_apply, id_eq]
  simpa only [dite_mul, zero_mul, Finset.univ_eq_attach B] using
    (Finset.sum_attach_eq_sum_dite B (fun i : {i // i ∈ B} ↦ v i * A i.1 j)).symm

/-- Restricting and canonically reindexing both vectors to `B` preserves their dot product
when the first vector vanishes outside `B`. -/
theorem dotProduct_restrictRows_eq_of_zero_off
    (B : Finset (Fin m))
    (w g : Fin m → ℝ)
    (hw_zero : ∀ i : Fin m, i ∉ B → w i = 0) :
    (fun k : Fin B.card ↦ w ((Finset.equivFin B).symm k).1) ⬝ᵥ
        (fun k : Fin B.card ↦ g ((Finset.equivFin B).symm k).1) =
      w ⬝ᵥ g := by
  -- Undo the equivalence, then restore the omitted zero summands outside `B`.
  change
    Finset.sum Finset.univ
      (fun k : Fin B.card ↦
        w ((Finset.equivFin B).symm k).1 * g ((Finset.equivFin B).symm k).1) =
      Finset.sum Finset.univ (fun i : Fin m ↦ w i * g i)
  calc
    _ = Finset.sum B.attach (fun i ↦ w i.1 * g i.1) := by
          simpa using (Finset.equivFin B).symm.sum_comp
            (fun i : {i // i ∈ B} ↦ w i.1 * g i.1)
    _ = Finset.sum B (fun i : Fin m ↦ w i * g i) := by
          simpa using Finset.sum_attach B (fun i : Fin m ↦ w i * g i)
    _ = Finset.sum Finset.univ (fun i : Fin m ↦ w i * g i) := by
          refine Finset.sum_subset (Finset.subset_univ B) ?_
          intro i _hi hiB
          rw [hw_zero i hiB, zero_mul]

/-- The row-restricted polyhedron of `A x ≤ b`, obtained by keeping only the inequalities indexed by
`B`. -/
@[expose] def rowRestrictedPolyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (B : Finset (Fin m)) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | rowSubmatrix A B *ᵥ x ≤ rowSubvector b B}

/-- A point belongs to the row-restricted polyhedron exactly when it satisfies the restricted
matrix system. -/
theorem mem_rowRestrictedPolyhedron_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (B : Finset (Fin m))
    (x : Fin n → ℝ) :
    x ∈ rowRestrictedPolyhedron A b B ↔ rowSubmatrix A B *ᵥ x ≤ rowSubvector b B :=
  Iff.rfl

/-- A point belongs to the row-restricted polyhedron exactly when it satisfies the original
inequalities indexed by `B`. -/
theorem mem_rowRestrictedPolyhedron_rows_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (B : Finset (Fin m))
    (x : Fin n → ℝ) :
    x ∈ rowRestrictedPolyhedron A b B ↔ ∀ i : Fin m, i ∈ B → (A *ᵥ x) i ≤ b i := by
  constructor
  · intro hx i hi
    rw [mem_rowRestrictedPolyhedron_iff] at hx
    simpa [rowSubmatrix, rowSubvector, mulVec_apply_eq_sum, submatrix_apply] using hx ⟨i, hi⟩
  · intro hx
    rw [mem_rowRestrictedPolyhedron_iff]
    intro i
    simpa [rowSubmatrix, rowSubvector, mulVec_apply_eq_sum, submatrix_apply] using hx i.1 i.2

/-- Reindexing the selected rows and their right-hand sides along `Finset.equivFin B`
presents the row-restricted polyhedron as a feasible region with `B.card` rows. -/
theorem rowRestrictedPolyhedron_eq_primal_feasible_region
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (B : Finset (Fin m)) :
    rowRestrictedPolyhedron A b B =
      primal_feasible_region
        ((rowSubmatrix A B).reindex (Finset.equivFin B) (Equiv.refl _))
        (rowSubvector b B ∘ (Finset.equivFin B).symm) := by
  ext x
  rw [mem_rowRestrictedPolyhedron_rows_iff, mem_primal_feasible_region_iff]
  constructor
  · intro hx k
    exact hx ((Finset.equivFin B).symm k).1 ((Finset.equivFin B).symm k).2
  · intro hx i hi
    have hk := hx ((Finset.equivFin B) ⟨i, hi⟩)
    simpa [rowSubmatrix, rowSubvector, reindex_apply, mulVec, dotProduct] using hk

/-- The row-restricted feasible region is a polyhedron, with a finite matrix
presentation indexed by `Fin B.card`. -/
theorem is_polyhedron_rowRestrictedPolyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (B : Finset (Fin m)) :
    is_polyhedron (rowRestrictedPolyhedron A b B) :=
  is_polyhedron_iff.mpr
    ⟨B.card, (rowSubmatrix A B).reindex (Finset.equivFin B) (Equiv.refl _),
      rowSubvector b B ∘ (Finset.equivFin B).symm,
      rowRestrictedPolyhedron_eq_primal_feasible_region A b B⟩

/-- A point satisfying every row inequality of `A x ≤ b` also satisfies the inequalities
indexed by `B`. -/
theorem primal_feasible_region_subset_rowRestrictedPolyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (B : Finset (Fin m)) :
    primal_feasible_region A b ⊆ rowRestrictedPolyhedron A b B := by
  -- A point satisfying every row inequality certainly satisfies the subfamily indexed by `B`.
  intro x hx
  rw [mem_rowRestrictedPolyhedron_rows_iff]
  intro i _hi
  exact hx i

end Matrix

/-- A row `j` of the system `A *ᵥ x ≤ b` is irredundant if removing that row strictly enlarges
the feasible set. -/
@[expose] def is_irredundant_row {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (j : Fin m) : Prop :=
  ∃ x : Fin n → ℝ,
    (∀ i : Fin m, i ≠ j → (A *ᵥ x) i ≤ b i) ∧
      b j < (A *ᵥ x) j

/-- A row is irredundant exactly when deleting it strictly enlarges the primal feasible region. -/
theorem is_irredundant_row_iff_ssubset_rowRestrictedPolyhedron {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (j : Fin m) :
    is_irredundant_row A b j ↔
      primal_feasible_region A b ⊂ Matrix.rowRestrictedPolyhedron A b (Finset.univ.erase j) := by
  classical
  rw [Set.ssubset_iff_of_subset
    (Matrix.primal_feasible_region_subset_rowRestrictedPolyhedron A b (Finset.univ.erase j))]
  constructor
  · rintro ⟨x, hrows, hj⟩
    refine ⟨x, (Matrix.mem_rowRestrictedPolyhedron_rows_iff A b _ x).2 ?_, ?_⟩
    · intro i hi
      exact hrows i (Finset.mem_erase.mp hi).1
    · intro hx
      exact (not_lt_of_ge (hx j)) hj
  · rintro ⟨x, hx, hnot⟩
    have hrows : ∀ i : Fin m, i ≠ j → (A *ᵥ x) i ≤ b i := by
      intro i hi
      exact (Matrix.mem_rowRestrictedPolyhedron_rows_iff A b _ x).1 hx i
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    refine ⟨x, hrows, lt_of_not_ge ?_⟩
    intro hj
    apply hnot
    intro i
    by_cases hi : i = j
    · simpa [hi] using hj
    · exact hrows i hi

variable {m n : ℕ}

/-- Keep the matrix rows indexed by `S` and set all other rows to zero. -/
@[expose] def Matrix.maskedInequalityMatrix
    (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j ↦ if i ∈ S then A i j else 0

/-- Keep the right-hand side entries indexed by `S` and set all others to zero. -/
@[expose] def Matrix.maskedInequalityRhs
    (b : Fin m → ℝ)
    (S : Finset (Fin m)) : Fin m → ℝ :=
  fun i ↦ if i ∈ S then b i else 0

/-- Every finite real inequality system has an equivalent presentation with the same row and
column dimensions in which every nonimplicit row is irredundant. Masking a row makes it
the tautology `0 ≤ 0`. -/
lemma exists_equivalent_row_irredundant_representation
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    ∃ A' : Matrix (Fin m) (Fin n) ℝ, ∃ b' : Fin m → ℝ,
      primal_feasible_region A' b' = primal_feasible_region A b ∧
        ∀ i : Fin m, ¬ is_implicit_equality A' b' i → is_irredundant_row A' b' i := by
  classical
  let presentations : Set (Finset (Fin m)) :=
    {S | primal_feasible_region (Matrix.maskedInequalityMatrix A S) (Matrix.maskedInequalityRhs b S) =
      primal_feasible_region A b}
  have huniv : Finset.univ ∈ presentations := by
    dsimp [presentations]
    -- Keeping every row leaves the original system unchanged.
    have hmatrix : Matrix.maskedInequalityMatrix A Finset.univ = A := by
      ext i j
      simp [Matrix.maskedInequalityMatrix]
    have hrhs : Matrix.maskedInequalityRhs b Finset.univ = b := by
      funext i
      simp [Matrix.maskedInequalityRhs]
    rw [hmatrix, hrhs]
  obtain ⟨S, _hS_sub, hS_minimal⟩ :=
    Set.Finite.exists_le_minimal (Set.toFinite presentations) huniv
  have hS_system :
      primal_feasible_region (Matrix.maskedInequalityMatrix A S) (Matrix.maskedInequalityRhs b S) =
        primal_feasible_region A b := by
    exact hS_minimal.prop
  refine
    ⟨Matrix.maskedInequalityMatrix A S, Matrix.maskedInequalityRhs b S, hS_system, ?_⟩
  intro i hi_not_implicit
  have hiS : i ∈ S := by
    by_contra hiS
    apply hi_not_implicit
    intro x hx
    -- A masked row is the tautological equality `0 = 0`, hence is implicit.
    simp [Matrix.maskedInequalityMatrix, Matrix.maskedInequalityRhs, Matrix.mulVec, hiS]
  let T : Finset (Fin m) := S.erase i
  have hT_ssubset : T ⊂ S := by
    simpa [T] using Finset.erase_ssubset hiS
  have hT_not_presentation : T ∉ presentations :=
    hS_minimal.not_prop_of_lt hT_ssubset
  have hT_ne :
      primal_feasible_region (Matrix.maskedInequalityMatrix A T) (Matrix.maskedInequalityRhs b T) ≠
        primal_feasible_region (Matrix.maskedInequalityMatrix A S) (Matrix.maskedInequalityRhs b S) := by
    intro hEq
    apply hT_not_presentation
    dsimp [presentations]
    exact hEq.trans hS_system
  have hS_subset_T :
      primal_feasible_region (Matrix.maskedInequalityMatrix A S) (Matrix.maskedInequalityRhs b S) ⊆
        primal_feasible_region (Matrix.maskedInequalityMatrix A T) (Matrix.maskedInequalityRhs b T) := by
    intro x hx q
    by_cases hqT : q ∈ T
    · have hqS : q ∈ S := Finset.mem_of_mem_erase hqT
      simpa [Matrix.maskedInequalityMatrix, Matrix.maskedInequalityRhs, Matrix.mulVec, hqT, hqS] using hx q
    · simp [Matrix.maskedInequalityMatrix, Matrix.maskedInequalityRhs, Matrix.mulVec, hqT]
  have hT_not_subset_S :
      ¬ primal_feasible_region (Matrix.maskedInequalityMatrix A T) (Matrix.maskedInequalityRhs b T) ⊆
        primal_feasible_region (Matrix.maskedInequalityMatrix A S) (Matrix.maskedInequalityRhs b S) := by
    intro hT_subset_S
    exact hT_ne (Set.Subset.antisymm hT_subset_S hS_subset_T)
  rcases Set.not_subset.mp hT_not_subset_S with ⟨x, hxT, hx_not_S⟩
  have hx_other :
      ∀ q : Fin m, q ≠ i →
        (Matrix.maskedInequalityMatrix A S *ᵥ x) q ≤ Matrix.maskedInequalityRhs b S q := by
    intro q hqi
    by_cases hqS : q ∈ S
    · have hqT : q ∈ T := by
        simp [T, hqS, hqi]
      simpa [Matrix.maskedInequalityMatrix, Matrix.maskedInequalityRhs, Matrix.mulVec, hqT, hqS] using hxT q
    · simp [Matrix.maskedInequalityMatrix, Matrix.maskedInequalityRhs, Matrix.mulVec, hqS]
  have hi_not_le :
      ¬ (Matrix.maskedInequalityMatrix A S *ᵥ x) i ≤ Matrix.maskedInequalityRhs b S i := by
    intro hi_le
    apply hx_not_S
    intro q
    by_cases hqi : q = i
    · simpa [hqi] using hi_le
    · exact hx_other q hqi
  -- Removing the retained row produces a point satisfying every other row and violating this one.
  exact ⟨x, hx_other, lt_of_not_ge hi_not_le⟩

/-- Deleting row `j` via `Fin.succAbove` keeps exactly the inequalities
indexed by rows different from `j`. -/
private lemma mem_deleteRow_mulVec_le_iff
    {m k : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin k) ℝ}
    {b : Fin (m + 1) → ℝ}
    (j : Fin (m + 1))
    (x : Fin k → ℝ) :
    Matrix.mulVec (A.submatrix (Fin.succAbove j) id) x ≤ b ∘ Fin.succAbove j ↔
      ∀ i : Fin (m + 1), i ≠ j → (Matrix.mulVec A x) i ≤ b i := by
  constructor
  · intro hx i hij
    rcases (Fin.eq_self_or_eq_succAbove j i) with rfl | ⟨r, rfl⟩
    · exact False.elim (hij rfl)
    · -- A row away from `j` is exactly one of the deleted-system rows.
      simpa [Matrix.mulVec] using hx r
  · intro hx r
    -- Every row in the deleted system comes from an ambient row different from `j`.
    simpa [Matrix.mulVec] using hx (j.succAbove r) (Fin.succAbove_ne j r)

/-- Deleting a row that is redundant leaves the feasible region unchanged. -/
private lemma deleteNonirredundantRow_preservesPolyhedron
    {m k : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin k) ℝ}
    {b : Fin (m + 1) → ℝ}
    (j : Fin (m + 1))
    (hj : ¬ is_irredundant_row A b j) :
    primal_feasible_region (A.submatrix (Fin.succAbove j) id) (b ∘ Fin.succAbove j) =
      primal_feasible_region A b := by
  ext x
  constructor
  · intro hx
    have hdeleted :
        ∀ i : Fin (m + 1), i ≠ j → (Matrix.mulVec A x) i ≤ b i :=
      (mem_deleteRow_mulVec_le_iff j x).1 ((mem_primal_feasible_region_iff _ _ _).1 hx)
    apply (mem_primal_feasible_region_iff _ _ _).2
    intro i
    by_cases hij : i = j
    · subst i
      -- A violation would witness irredundancy of the deleted row.
      have hnot_strict : ¬ (b j < (Matrix.mulVec A x) j) := by
        intro hj_strict
        exact hj ⟨x, hdeleted, hj_strict⟩
      exact le_of_not_gt hnot_strict
    · exact hdeleted i hij
  · intro hx
    -- Feasibility for the full system obviously restricts to the deleted subsystem.
    apply (mem_primal_feasible_region_iff _ _ _).2
    exact (mem_deleteRow_mulVec_le_iff j x).2 fun i _ ↦
      ((mem_primal_feasible_region_iff _ _ _).1 hx) i

/-- Every nonempty feasible region has a finite equivalent inequality presentation in which
each nonimplicit row is irredundant. -/
lemma exists_irredundant_presentation_of_nonempty_polyhedron
    {m k : ℕ}
    {A : Matrix (Fin m) (Fin k) ℝ}
    {b : Fin m → ℝ}
    (h_nonempty : (primal_feasible_region A b).Nonempty) :
    ∃ m' : ℕ, ∃ A' : Matrix (Fin m') (Fin k) ℝ, ∃ b' : Fin m' → ℝ,
      primal_feasible_region A' b' = primal_feasible_region A b ∧
        ∀ i : Fin m', ¬ is_implicit_equality A' b' i → is_irredundant_row A' b' i := by
  obtain ⟨A', b', hEq, hminimal⟩ := exists_equivalent_row_irredundant_representation A b
  exact ⟨m, A', b', hEq, hminimal⟩
