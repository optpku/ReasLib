/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.Integral
public import ReasLib.Optimization.MixedInteger
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An integral triangular equality system

An explicit upper triangular integer matrix has a two-by-two minor of determinant
two, so it fails total unimodularity. For every integer right-hand side, back
substitution gives a unique solution and all its coordinates are integers.
Each real equality fiber is therefore an integral singleton.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.12.
-/

open scoped Matrix IntegerVectorNotation

public section

namespace ReasLib.Optimization.IntegerProgramming.TriangularEqualitySystem

/-- The upper triangular integer matrix with rows `(1, 1, 1)`, `(0, -1, 1)`, and `(0, 0, 1)`. -/
@[expose] def intMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![(1 : ℤ), 1, 1;
    0, -1, 1;
    0, 0, 1]

/-- The real coefficient matrix obtained by casting each entry of `intMatrix`. -/
@[expose] def realMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  intMatrix.map (Int.castRingHom ℝ)

/-- The real solution set of the triangular system `A x = b` for an integer right-hand side `b`. -/
@[expose] def equalityFiber (b : Fin 3 → ℤ) : Set (Fin 3 → ℝ) :=
  {x | realMatrix *ᵥ x = fun i ↦ (b i : ℝ)}

/-- The explicit integer solution of the triangular system with right-hand side `b`. -/
@[expose] def intSolution (b : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![b 0 + b 1 - 2 * b 2, b 2 - b 1, b 2]

/-- The real point obtained by casting each coordinate of the explicit integer solution. -/
@[expose] def realSolution (b : Fin 3 → ℤ) : Fin 3 → ℝ :=
  fun i ↦ (intSolution b i : ℝ)

/-- The submatrix on rows `0, 1` and columns `1, 2` is `!![1, 1; -1, 1]`. -/
lemma minor_eq :
    intMatrix.submatrix ![0, 1] ![1, 2] = !![(1 : ℤ), 1; -1, 1] := by
  -- Compute the four entries of the selected minor directly.
  ext i j
  fin_cases i <;> fin_cases j <;> simp [intMatrix]

/-- The minor on rows `0, 1` and columns `1, 2` has determinant `2`. -/
lemma det_minor_eq_two :
    Matrix.det (intMatrix.submatrix ![0, 1] ![1, 2]) = (2 : ℤ) := by
  -- Rewrite to the explicit `2 × 2` matrix and evaluate its determinant.
  rw [minor_eq, Matrix.det_fin_two_of]
  norm_num

/-- The triangular integer coefficient matrix is not totally unimodular. -/
theorem not_isTotallyUnimodular :
    ¬ intMatrix.IsTotallyUnimodular := by
  intro hTU
  -- A totally unimodular matrix forces this bad minor determinant to be a sign value.
  have hminor :
      Matrix.det (intMatrix.submatrix ![0, 1] ![1, 2]) ∈
        Set.range (SignType.cast : SignType → ℤ) :=
    (Matrix.isTotallyUnimodular_iff intMatrix).1 hTU 2 ![0, 1] ![1, 2]
  rw [det_minor_eq_two] at hminor
  -- But `2` is not one of `0`, `1`, or `-1`.
  rw [SignType.range_eq (SignType.cast : SignType → ℤ)] at hminor
  norm_num at hminor

/-- The first row of the real coefficient matrix sends `x` to `x₀ + x₁ + x₂`. -/
lemma mulVec_zero (x : Fin 3 → ℝ) :
    (realMatrix *ᵥ x) 0 = x 0 + x 1 + x 2 := by
  -- Expand the dot product against the first row of the matrix.
  simp [realMatrix, intMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]

/-- The second row of the real coefficient matrix sends `x` to `-x₁ + x₂`. -/
lemma mulVec_one (x : Fin 3 → ℝ) :
    (realMatrix *ᵥ x) 1 = -x 1 + x 2 := by
  -- Expand the dot product against the second row of the matrix.
  simp [realMatrix, intMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]

/-- The third row of the real coefficient matrix sends `x` to `x₂`. -/
lemma mulVec_two (x : Fin 3 → ℝ) :
    (realMatrix *ᵥ x) 2 = x 2 := by
  -- Expand the dot product against the third row of the matrix.
  simp [realMatrix, intMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]

/-- The explicit real solution satisfies the triangular system with integer right-hand side `b`. -/
lemma realSolution_mem_equalityFiber (b : Fin 3 → ℤ) :
    realSolution b ∈ equalityFiber b := by
  -- Check the three row equations of the triangular system directly.
  ext i
  fin_cases i
  · simp [mulVec_zero, realSolution, intSolution]
    ring
  · simp [mulVec_one, realSolution, intSolution]
  · simp [mulVec_two, realSolution, intSolution]

/-- Every feasible real point for the right-hand side `b` equals the explicit solution. -/
lemma eq_realSolution_of_mem_equalityFiber
    {b : Fin 3 → ℤ} {x : Fin 3 → ℝ} (hx : x ∈ equalityFiber b) :
    x = realSolution b := by
  -- Read the third, second, and first equations in order and back-substitute.
  have hAx : realMatrix *ᵥ x = fun i ↦ (b i : ℝ) := hx
  have hx2 : x 2 = (b 2 : ℝ) := by
    simpa [mulVec_two] using congrFun hAx 2
  have hx1eq : -x 1 + x 2 = (b 1 : ℝ) := by
    simpa [mulVec_one] using congrFun hAx 1
  have hx1 : x 1 = (b 2 : ℝ) - (b 1 : ℝ) := by
    linarith [hx1eq, hx2]
  have hx0eq : x 0 + x 1 + x 2 = (b 0 : ℝ) := by
    simpa [mulVec_zero] using congrFun hAx 0
  have hx0 : x 0 = (b 0 : ℝ) + (b 1 : ℝ) - 2 * (b 2 : ℝ) := by
    linarith [hx0eq, hx1, hx2]
  -- Equality of the three coordinates gives equality of vectors.
  ext i
  fin_cases i
  · simpa [realSolution, intSolution] using hx0
  · simpa [realSolution, intSolution] using hx1
  · simpa [realSolution, intSolution] using hx2

/-- The real equality fiber consists of the single point given by the explicit solution. -/
lemma equalityFiber_eq_singleton (b : Fin 3 → ℤ) :
    equalityFiber b = {realSolution b} := by
  -- The explicit solution is feasible, and the triangular system has no other solution.
  rw [Set.eq_singleton_iff_unique_mem]
  refine ⟨realSolution_mem_equalityFiber b, ?_⟩
  intro x hx
  exact eq_realSolution_of_mem_equalityFiber hx

/-- The explicit real solution lies in the embedded integer lattice `ℤ^3`. -/
lemma realSolution_mem_integerVectors (b : Fin 3 → ℤ) :
    realSolution b ∈ ℤ^3 := by
  exact mem_integerVectors_iff.mpr ⟨intSolution b, rfl⟩

/-- The integer points of the real equality fiber form the singleton containing the explicit solution. -/
lemma equalityFiber_inter_integerVectors (b : Fin 3 → ℤ) :
    equalityFiber b ∩ ℤ^3 = {realSolution b} := by
  -- The only feasible point is already integral, so intersecting with `ℤ^3` does not change the
  -- singleton feasible set.
  ext x
  constructor
  · intro hx
    have hx' : x ∈ equalityFiber b := hx.1
    rw [equalityFiber_eq_singleton] at hx'
    simpa using hx'
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨realSolution_mem_equalityFiber b, realSolution_mem_integerVectors b⟩

/-- The real equality fiber is integral for every integer right-hand side. -/
theorem is_integral_equalityFiber
    (b : Fin 3 → ℤ) :
    is_integral (equalityFiber b) := by
  rw [equalityFiber_eq_singleton]
  exact is_integral_singleton ⟨intSolution b, rfl⟩

/-- For every integer right-hand side, the real equality fiber equals the convex hull of its integer
points. -/
theorem equalityFiber_eq_convexHull_integerPoints
    (b : Fin 3 → ℤ) :
    equalityFiber b =
      convexHull ℝ (equalityFiber b ∩ ℤ^3) := by
  rw [equalityFiber_inter_integerVectors, convexHull_singleton, equalityFiber_eq_singleton]

end ReasLib.Optimization.IntegerProgramming.TriangularEqualitySystem
