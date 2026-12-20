/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.Ring

/-!
# Matrix recovery by quadratic polarization

`Matrix.ofQuadraticEvaluation` constructs a symmetric matrix from values of a real
function on standard basis vectors and their pairwise sums. The construction is
linear in the function. For a quadratic form it agrees with the matrix of the
associated bilinear form, so the resulting matrix evaluates back to the original
quadratic form.
-/

@[expose] public section

open scoped BigOperators

namespace Matrix

universe u

noncomputable section

/-- The symmetric matrix obtained by polarizing the values of a real function on standard
basis vectors and their pairwise sums. -/
def ofQuadraticEvaluation {ι : Type u} [Fintype ι] [DecidableEq ι]
    (Q : (ι → ℝ) → ℝ) : Matrix ι ι ℝ := fun i j ↦
  (Q (fun k ↦ (if k = i then 1 else 0) + (if k = j then 1 else 0)) -
    Q (fun k ↦ if k = i then 1 else 0) - Q (fun k ↦ if k = j then 1 else 0)) / 2

/-- Each entry of the polarization matrix is half the difference between the function's
value on the sum of two standard basis vectors and its values on those vectors separately. -/
theorem ofQuadraticEvaluation_apply {ι : Type u} [Fintype ι] [DecidableEq ι]
    (Q : (ι → ℝ) → ℝ) (i j : ι) :
    ofQuadraticEvaluation Q i j =
      (Q (fun k ↦ (if k = i then 1 else 0) + (if k = j then 1 else 0)) -
        Q (fun k ↦ if k = i then 1 else 0) -
          Q (fun k ↦ if k = j then 1 else 0)) / 2 := by
  -- This is the polarization formula used to define each matrix entry.
  rfl

/-- Polarization commutes with linear combinations of arbitrary real evaluation functions,
with arbitrary real coefficients. -/
theorem ofQuadraticEvaluation_linearCombination {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) (Q R : (ι → ℝ) → ℝ) :
    ofQuadraticEvaluation (fun Z ↦ a * Q Z + b * R Z) =
      a • ofQuadraticEvaluation Q +
        b • ofQuadraticEvaluation R := by
  -- Expand one polarization entry; linearity is ordinary scalar ring arithmetic.
  ext i j
  rw [ofQuadraticEvaluation_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    ofQuadraticEvaluation_apply,
    ofQuadraticEvaluation_apply]
  simp only [smul_eq_mul]
  ring

/-- Polarization of a quadratic form agrees with its canonical matrix. -/
theorem ofQuadraticEvaluation_eq_toMatrix' {ι : Type u} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticForm ℝ (ι → ℝ)) :
    ofQuadraticEvaluation (fun Z ↦ Q Z) = Q.toMatrix' := by
  -- Compare both matrices on pairs of standard basis vectors.
  ext i j
  rw [ofQuadraticEvaluation_apply, QuadraticForm.toMatrix',
    LinearMap.toMatrix₂'_apply, QuadraticMap.associated_apply]
  have basis_i : (fun k : ι ↦ if k = i then (1 : ℝ) else 0) = Pi.single i 1 := by
    funext k
    simp [Pi.single_apply, eq_comm]
  have basis_j : (fun k : ι ↦ if k = j then (1 : ℝ) else 0) = Pi.single j 1 := by
    funext k
    simp [Pi.single_apply, eq_comm]
  have basis_add : (fun k : ι ↦
      (if k = i then (1 : ℝ) else 0) + if k = j then 1 else 0) =
      Pi.single i 1 + Pi.single j 1 := by
    funext k
    simp [Pi.single_apply, eq_comm]
  have quadratic_basis_i := congrArg (Q : (ι → ℝ) → ℝ) basis_i
  have quadratic_basis_j := congrArg (Q : (ι → ℝ) → ℝ) basis_j
  have quadratic_basis_add := congrArg (Q : (ι → ℝ) → ℝ) basis_add
  rw [quadratic_basis_add, quadratic_basis_i, quadratic_basis_j]
  simp only [Module.End.smul_def, QuadraticMap.half_moduleEnd_apply_eq_half_smul, smul_eq_mul]
  norm_num
  ring_nf

/-- The polarization matrix of a quadratic form evaluates back to that form. -/
theorem ofQuadraticEvaluation_quadraticForm_apply {ι : Type u} [Fintype ι]
    [DecidableEq ι] (Q : QuadraticForm ℝ (ι → ℝ)) (Z : ι → ℝ) :
    (∑ i, ∑ j, ofQuadraticEvaluation (fun X ↦ Q X) i j * Z i * Z j) = Q Z := by
  -- Pass through the associated bilinear form and evaluate it on the diagonal.
  rw [ofQuadraticEvaluation_eq_toMatrix', ← QuadraticMap.associated_eq_self_apply ℝ Q Z,
    ← Matrix.toBilin'_toMatrix' Q.associated, Matrix.toBilin'_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have matrix_entry : Q.toMatrix' i j =
      LinearMap.BilinForm.toMatrix' Q.associated i j := rfl
  rw [matrix_entry]
  ring

end

end Matrix
