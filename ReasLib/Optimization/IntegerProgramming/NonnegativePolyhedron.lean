/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import ReasLib.Analysis.Convex.MatrixPolyhedron.ExposedFace
import ReasLib.Analysis.Convex.MinimalFace
import ReasLib.Analysis.Convex.RecessionCone.Set
public import ReasLib.Optimization.IntegerProgramming.IntegerHull
public import ReasLib.Optimization.LinearProgramming
public import ReasLib.Optimization.MixedInteger

/-!
# Nonnegative matrix polyhedra

This module studies `Ax ≤ b` in the nonnegative orthant of real coordinate space.
It represents the nonnegativity constraints by appending the rows of `-I`,
establishes rationality for integral and rational data, and proves that the
lineality space is trivial. For integral `A`, flooring a real right-hand side
coordinatewise preserves the nonnegative integer feasible set.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 4.2 and 4.12.
-/

public section

open scoped BigOperators Matrix

section
variable {m n : ℕ}

/-- The stacked constraint matrix encoding `A x ≤ b` together with the
nonnegativity constraints `x ≥ 0`. -/
@[expose] def nonnegativeConstraintMatrix
    (A : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin (m + n)) (Fin n) ℤ :=
  (Matrix.fromRows A (-(1 : Matrix (Fin n) (Fin n) ℤ))).reindex finSumFinEquiv (Equiv.refl _)

/-- The stacked right-hand side encoding the inequalities `A x ≤ b` and
`-x ≤ 0`. -/
@[expose] def nonnegativeConstraintRhs
    (b : Fin m → ℤ) :
    Fin (m + n) → ℤ :=
  Sum.elim b (fun _ ↦ 0) ∘ finSumFinEquiv.symm

/-- The polyhedron `{x | A x ≤ b, x ≥ 0}` attached to an integral matrix `A` and an integral
right-hand side `b`, viewed inside `ℝ^n`. -/
@[expose] def nonnegative_matrix_polyhedron
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : Set (Fin n → ℝ) :=
  {x | (A.map (Int.castRingHom ℝ)) *ᵥ x ≤ (fun i ↦ (b i : ℝ)) ∧ 0 ≤ x}

/-- Membership in `nonnegative_matrix_polyhedron` is equivalent to satisfying the defining linear
inequalities and nonnegativity constraints. -/
theorem mem_nonnegative_matrix_polyhedron_iff
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ} {x : Fin n → ℝ} :
    x ∈ nonnegative_matrix_polyhedron A b ↔
      (∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) ∧ ∀ j, 0 ≤ x j := by
  constructor
  · rintro ⟨hAx, hx0⟩
    refine ⟨?_, fun j => hx0 j⟩
    intro i
    simpa [Matrix.mulVec, dotProduct] using hAx i
  · rintro ⟨hAx, hx0⟩
    refine ⟨?_, fun j => hx0 j⟩
    intro i
    simpa [Matrix.mulVec, dotProduct] using hAx i

/-- The nonnegative system is the standard stacked polyhedron
`[A ; -I] x ≤ (b, 0)`. -/
lemma nonnegative_matrix_polyhedron_eq_polyhedron_le_set
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    nonnegative_matrix_polyhedron A b =
      primal_feasible_region
        ((nonnegativeConstraintMatrix A).map (Int.castRingHom ℝ))
        (fun i ↦ (nonnegativeConstraintRhs b i : ℝ)) := by
  ext x
  constructor
  · rintro ⟨hAx, hx0⟩
    rw [mem_primal_feasible_region_iff]
    intro i
    -- Split the stacked row into an original inequality row or a nonnegativity row.
    cases h : finSumFinEquiv.symm i with
    | inl r =>
        simpa [nonnegativeConstraintMatrix, nonnegativeConstraintRhs, h, Matrix.mulVec,
          dotProduct] using hAx r
    | inr s =>
        have hs : 0 ≤ ∑ j, (((1 : Matrix (Fin n) (Fin n) ℤ) s j : ℝ) * x j) := by
          simpa [Matrix.one_apply, dotProduct] using hx0 s
        simpa [nonnegativeConstraintMatrix, nonnegativeConstraintRhs, h, Matrix.mulVec,
          dotProduct] using hs
  · rw [mem_primal_feasible_region_iff]
    intro hx
    refine ⟨?_, ?_⟩
    · intro r
      let i : Fin (m + n) := finSumFinEquiv (Sum.inl r)
      have hi := hx i
      simpa [nonnegativeConstraintMatrix, nonnegativeConstraintRhs, i, Matrix.mulVec,
        dotProduct] using hi
    · intro s
      let i : Fin (m + n) := finSumFinEquiv (Sum.inr s)
      have hi := hx i
      have hi' : 0 ≤ ∑ j, (((1 : Matrix (Fin n) (Fin n) ℤ) s j : ℝ) * x j) := by
        simpa [nonnegativeConstraintMatrix, nonnegativeConstraintRhs, i, Matrix.mulVec,
          dotProduct] using hi
      simpa [Matrix.one_apply, dotProduct] using hi'

/-- The nonnegative system is a polyhedron because it is already a finite
stacked linear-inequality system. -/
lemma nonnegative_matrix_polyhedron_is_polyhedron
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    is_polyhedron (nonnegative_matrix_polyhedron A b) := by
  -- Reuse the stacked-system presentation as the canonical polyhedral description.
  refine ⟨m + n, (nonnegativeConstraintMatrix A).map (Int.castRingHom ℝ),
    (fun i ↦ (nonnegativeConstraintRhs b i : ℝ)), ?_⟩
  exact nonnegative_matrix_polyhedron_eq_polyhedron_le_set A b

/-- The convex hull of the integer points satisfying `A x ≤ b` and `x ≥ 0`
is contained in the continuous polyhedron defined by those inequalities. -/
theorem IntegerHull.convexHull_points_subset_nonnegativePolyhedron
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    convexHull ℝ (IntegerHull.points (nonnegative_matrix_polyhedron A b)) ⊆
      nonnegative_matrix_polyhedron A b := by
  refine convexHull_min ?_ (nonnegative_matrix_polyhedron_is_polyhedron A b).convex
  intro x hx
  exact (IntegerHull.mem_points_iff.mp hx).1

/-- The rational matrix `[A; −I]` obtained by casting the stacked integral constraint matrix
for `A x ≤ b` and `x ≥ 0`. -/
@[expose] def nonnegativeConstraintMatrixRat
    (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin (m + n)) (Fin n) ℚ :=
  (nonnegativeConstraintMatrix A).map (Int.castRingHom ℚ)

/-- The rational right-hand side `(b, 0)` obtained by casting the stacked integral right-hand side. -/
@[expose] def nonnegativeConstraintRhsRat (b : Fin m → ℤ) : Fin (m + n) → ℚ :=
  fun i ↦ (nonnegativeConstraintRhs b i : ℚ)

/-- The nonnegative integral system has the rational presentation `[A; −I] x ≤ (b, 0)`. -/
theorem nonnegative_matrix_polyhedron_eq_rational
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    nonnegative_matrix_polyhedron A b =
      rational_matrix_polyhedron (nonnegativeConstraintMatrixRat A)
        (nonnegativeConstraintRhsRat b) := by
  change nonnegative_matrix_polyhedron A b =
    primal_feasible_region
      (((nonnegativeConstraintMatrix A).map (Int.castRingHom ℚ)).map (Rat.castHom ℝ))
      (fun i ↦ ((nonnegativeConstraintRhs b i : ℚ) : ℝ))
  rw [nonnegative_matrix_polyhedron_eq_polyhedron_le_set A b]
  congr 1

/-- The nonnegative system is a rational polyhedron because both the
constraint matrix and the right-hand side are integral. -/
lemma nonnegative_matrix_polyhedron_is_rational
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    is_rational_polyhedron (nonnegative_matrix_polyhedron A b) := by
  exact ⟨m + n, nonnegativeConstraintMatrixRat A, nonnegativeConstraintRhsRat b,
    nonnegative_matrix_polyhedron_eq_rational A b⟩

/-- Every equality face `face_set (nonnegative_matrix_polyhedron A b) c δ`
is again a polyhedron after adjoining the two rows `c` and `-c`. -/
lemma face_set_nonnegative_matrix_polyhedron_is_polyhedron
    (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ)
    (c : Fin n → ℝ)
    (δ : ℝ) :
    is_polyhedron (face_set (nonnegative_matrix_polyhedron A b) c δ) := by
  rw [nonnegative_matrix_polyhedron_eq_polyhedron_le_set]
  exact MatrixPolyhedron.isPolyhedron_faceSet _ _ _ _

/-- Once the nonnegative polyhedron is nonempty, the nonnegativity
constraints force every lineality direction to vanish. -/
lemma eq_zero_of_mem_linealitySpace_nonnegative_matrix_polyhedron
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {r x : Fin n → ℝ}
    (hr : r ∈ linealitySpace ℝ (nonnegative_matrix_polyhedron A b))
    (hx : x ∈ nonnegative_matrix_polyhedron A b) :
    r = 0 := by
  -- Evaluate the lineality condition at a scalar that forces one coordinate to `-1`.
  rw [mem_linealitySpace_iff] at hr
  ext j
  by_cases hrj : r j = 0
  · simp [hrj]
  · let a : ℝ := (-x j - 1) / r j
    have hxa : x + a • r ∈ nonnegative_matrix_polyhedron A b := hr hx a
    have hnonneg : 0 ≤ (x + a • r) j := (mem_nonnegative_matrix_polyhedron_iff.mp hxa).2 j
    have hcoord : (x + a • r) j = -1 := by
      dsimp [a]
      field_simp [hrj]
      ring
    rw [hcoord] at hnonneg
    linarith

end

namespace ReasLib.Optimization.IntegerProgramming

variable {m n : ℕ}

/-- The nonnegative integer solutions to `A x ≤ b` for an integer matrix and a real right-hand
side, viewed in `ℝ^n` via the usual embedding of integer vectors. -/
@[expose] def nonnegativeIntegerFeasibleSet
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  integerVectors n ∩ {x | (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j, (A i j : ℝ) * x j ≤ b i}

/-- Choosing the integer vector underlying a point of `integerVectors n` turns every row sum
`∑ j Aᵢⱼ xⱼ` into an integer. -/
lemma integerRowSum_eq_intCast
    (A : Matrix (Fin m) (Fin n) ℤ) {x : Fin n → ℝ} (i : Fin m)
    (hx : x ∈ integerVectors n) :
    ∃ z : ℤ, ∑ j, (A i j : ℝ) * x j = (z : ℝ) := by
  rcases (mem_integerVectors_iff).1 hx with ⟨z, rfl⟩
  refine ⟨∑ j, A i j * z j, ?_⟩
  calc
    ∑ j, (A i j : ℝ) * (z j : ℝ)
        = ∑ j, ((A i j * z j : ℤ) : ℝ) := by
            refine Finset.sum_congr rfl (fun j _ ↦ by simp [Int.cast_mul])
    _ = ((∑ j, A i j * z j : ℤ) : ℝ) := by
          simp

/-- Every row sum of an integer vector against an integral matrix is an integer. -/
lemma integerRowSum_mem_intCastRange
    (A : Matrix (Fin m) (Fin n) ℤ) {x : Fin n → ℝ} (i : Fin m)
    (hx : x ∈ integerVectors n) :
    (∑ j, (A i j : ℝ) * x j) ∈ Set.range ((↑) : ℤ → ℝ) := by
  rcases integerRowSum_eq_intCast A i hx with ⟨z, hz⟩
  exact ⟨z, hz.symm⟩

/-- An integral real number is bounded by `b` exactly when it is bounded by the real cast of
`⌊b⌋`. -/
lemma real_le_floor_iff_of_mem_intCastRange
    {r b : ℝ} (hr : r ∈ Set.range ((↑) : ℤ → ℝ)) :
    r ≤ b ↔ r ≤ ((⌊b⌋ : ℤ) : ℝ) := by
  rcases hr with ⟨z, rfl⟩
  constructor
  · intro hz
    exact Int.cast_le.2 ((Int.le_floor).2 hz)
  · intro hz
    exact hz.trans (Int.floor_le b)

/-- For an integer matrix, the nonnegative integer solutions to `A x ≤ b` are exactly the
integer points of the nonnegative polyhedron with right-hand side `⌊b⌋`. -/
theorem mem_nonnegativeIntegerFeasibleSet_iff_floor
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ nonnegativeIntegerFeasibleSet A b ↔
      x ∈ nonnegative_matrix_polyhedron A (fun i ↦ ⌊b i⌋) ∩ integerVectors n := by
  rw [nonnegativeIntegerFeasibleSet, Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_setOf_eq,
    mem_nonnegative_matrix_polyhedron_iff]
  constructor
  · rintro ⟨hxint, hxnonneg, hAx⟩
    refine ⟨?_, hxint⟩
    refine ⟨?_, hxnonneg⟩
    intro i
    have hrow := integerRowSum_mem_intCastRange A i hxint
    exact (real_le_floor_iff_of_mem_intCastRange hrow).1 (hAx i)
  · rintro ⟨⟨hAx, hxnonneg⟩, hxint⟩
    refine ⟨hxint, hxnonneg, ?_⟩
    intro i
    have hrow := integerRowSum_mem_intCastRange A i hxint
    exact (real_le_floor_iff_of_mem_intCastRange hrow).2 (hAx i)

section

variable {m n : ℕ}

/-- The stacked rational constraint matrix encoding `A x ≤ b` together
with the nonnegativity constraints `x ≥ 0`. -/
private def rationalNonnegativeConstraintMatrix
    (A : Matrix (Fin m) (Fin n) ℚ) :
    Matrix (Fin (m + n)) (Fin n) ℚ :=
  (Matrix.fromRows A (-(1 : Matrix (Fin n) (Fin n) ℚ))).reindex finSumFinEquiv (Equiv.refl _)

/-- The stacked rational right-hand side encoding `A x ≤ b` and
`-x ≤ 0`. -/
private def rationalNonnegativeConstraintRhs
    (b : Fin m → ℚ) :
    Fin (m + n) → ℚ :=
  Sum.elim b (fun _ ↦ 0) ∘ finSumFinEquiv.symm

/-- The nonnegative rational polyhedron `{x ∈ ℝ^n_+ | A x ≤ b}` attached to rational data `A`
and `b`. -/
@[expose] def nonnegativeRationalPolyhedron
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : Set (Fin n → ℝ) :=
  nonnegativePolyhedronLe (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ))

/-- Membership in `nonnegativeRationalPolyhedron A b` is equivalent to satisfying the
defining rational linear inequalities together with the nonnegativity constraints. -/
theorem mem_nonnegativeRationalPolyhedron_iff
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} {x : Fin n → ℝ} :
    x ∈ nonnegativeRationalPolyhedron A b ↔
      (∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) ∧ ∀ j, 0 ≤ x j := by
  rw [nonnegativeRationalPolyhedron, mem_nonnegativePolyhedronLe_iff]
  simp only [Pi.le_def, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.coe_castHom]

/-- The rational nonnegative system is the standard stacked polyhedron
`[A ; -I] x ≤ (b, 0)`. -/
private lemma nonnegativeRationalPolyhedron_eq_augmented
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    nonnegativeRationalPolyhedron A b =
      rational_matrix_polyhedron
        (rationalNonnegativeConstraintMatrix A)
        (rationalNonnegativeConstraintRhs b) := by
  ext x
  change (x ∈ rational_matrix_polyhedron A b ∧ 0 ≤ x) ↔ _
  constructor
  · rintro ⟨hAx, hx0⟩
    -- Split the stacked row into an original inequality row or a nonnegativity row.
    rw [mem_rational_matrix_polyhedron] at hAx ⊢
    intro i
    cases h : finSumFinEquiv.symm i with
    | inl r =>
        simpa [rationalNonnegativeConstraintMatrix, rationalNonnegativeConstraintRhs, h,
          Matrix.mulVec, dotProduct] using hAx r
    | inr s =>
        have hs : ∑ j, (((1 : Matrix (Fin n) (Fin n) ℚ)) s j : ℝ) * x j = x s := by
          rw [Finset.sum_eq_single s]
          · simp
          · intro j _ hjs
            apply mul_eq_zero.mpr
            left
            have hsj : ¬ s = j := by
              exact fun hs => hjs hs.symm
            simp [hsj]
          · simp
        simpa [rationalNonnegativeConstraintMatrix, rationalNonnegativeConstraintRhs, h,
          Matrix.mulVec, dotProduct, hs] using hx0 s
  · intro hx
    rw [mem_rational_matrix_polyhedron] at hx
    refine ⟨?_, ?_⟩
    · rw [mem_rational_matrix_polyhedron]
      intro r
      let i : Fin (m + n) := finSumFinEquiv (Sum.inl r)
      have hi := hx i
      simpa [rationalNonnegativeConstraintMatrix, rationalNonnegativeConstraintRhs, i,
        Matrix.mulVec, dotProduct] using hi
    · intro s
      let i : Fin (m + n) := finSumFinEquiv (Sum.inr s)
      have hi := hx i
      have hs : ∑ j, (((1 : Matrix (Fin n) (Fin n) ℚ)) s j : ℝ) * x j = x s := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro j _ hjs
          apply mul_eq_zero.mpr
          left
          have hsj : ¬ s = j := by
            exact fun hs => hjs hs.symm
          simp [hsj]
        · simp
      simpa [rationalNonnegativeConstraintMatrix, rationalNonnegativeConstraintRhs, i,
        Matrix.mulVec, dotProduct, hs] using hi

/-- The rational nonnegative system is a rational polyhedron. -/
theorem nonnegativeRationalPolyhedron_isRational
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    is_rational_polyhedron (nonnegativeRationalPolyhedron A b) := by
  exact is_rational_polyhedron_iff.mpr
    ⟨m + n, rationalNonnegativeConstraintMatrix A, rationalNonnegativeConstraintRhs b,
      nonnegativeRationalPolyhedron_eq_augmented A b⟩

/-- The rational nonnegative polyhedron is convex because it is an
augmented linear-inequality system. -/
theorem nonnegativeRationalPolyhedron_convex
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    Convex ℝ (nonnegativeRationalPolyhedron A b) := by
  -- Rewrite to the augmented polyhedron and reuse the standard matrix-inequality convexity lemma.
  simpa [nonnegativeRationalPolyhedron_eq_augmented, rational_matrix_polyhedron] using
    convex_primal_feasible_region
      ((rationalNonnegativeConstraintMatrix A).map (Rat.castHom ℝ))
      (fun i ↦ (rationalNonnegativeConstraintRhs b i : ℝ))

/-- If a set `F` lies in the nonnegative rational polyhedron and
contains a lineality direction `r`, then `r = 0`. The proof uses a large negative multiple of `r`
to contradict nonnegativity in any nonzero coordinate. -/
private lemma lineality_eq_zero_of_subset_nonnegativeRational
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Set (Fin n → ℝ)} (hF_subset : F ⊆ nonnegativeRationalPolyhedron A b)
    {r x : Fin n → ℝ}
    (hr : r ∈ linealitySpace ℝ F)
    (hx : x ∈ F) :
    r = 0 := by
  rw [mem_linealitySpace_iff] at hr
  ext j
  by_contra hne
  let a : ℝ := (-x j - 1) / r j
  have hxaF : x + a • r ∈ F := hr hx a
  have hxa_nonneg :
      0 ≤ x j + a * r j := by
    have hxaP : x + a • r ∈ nonnegativeRationalPolyhedron A b := hF_subset hxaF
    have hcoord := (mem_nonnegativeRationalPolyhedron_iff.mp hxaP).2 j
    simpa [a, Pi.add_apply, Pi.smul_apply, mul_comm, mul_left_comm, mul_assoc] using hcoord
  have hrj : r j ≠ 0 := by
    simpa using hne
  have hcalc : x j + a * r j = -1 := by
    dsimp [a]
    field_simp [hrj]
    ring
  linarith [hxa_nonneg]

/-- Once the nonnegative rational polyhedron is nonempty, its
lineality space is trivial. -/
theorem lineality_eq_zero_of_nonnegativeRational
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {r x : Fin n → ℝ}
    (hr : r ∈ linealitySpace ℝ (nonnegativeRationalPolyhedron A b))
    (hx : x ∈ nonnegativeRationalPolyhedron A b) :
    r = 0 := by
  -- Specialize the subset version to the ambient polyhedron itself.
  exact
    lineality_eq_zero_of_subset_nonnegativeRational
      (A := A) (b := b) (F := nonnegativeRationalPolyhedron A b) (fun _ hx' ↦ hx') hr hx

/-- Every minimal face of the nonnegative rational polyhedron is
pointed, because any lineality direction would violate the nonnegativity constraints at a point of
that face. -/
private lemma minimalFace_pointed_of_nonnegativeRational
    {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {F : Set (Fin n → ℝ)}
    (hF : IsMinimalFaceOf ℝ (nonnegativeRationalPolyhedron A b) F) :
    is_pointed ℝ F := by
  rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
  intro r hr
  rcases IsMinimalFaceOf.nonempty ℝ hF with ⟨x, hxF⟩
  -- Apply the subset version to the minimal face itself.
  exact
    lineality_eq_zero_of_subset_nonnegativeRational
      (A := A) (b := b) (F := F) (IsMinimalFaceOf.subset ℝ hF) hr hxF

end

end ReasLib.Optimization.IntegerProgramming
