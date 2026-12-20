/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.MatrixFactorization
public import ReasLib.Analysis.Matrix.FrobeniusCoordinates
public import ReasLib.Analysis.Calculus.LSmooth.GradientBounds
import ReasLib.Analysis.Calculus.LeastSquares
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum

/-!
# Block gradients of the Frobenius factorization loss

Fixing either factor in `‖XY - A‖² / 2` gives a least-squares objective in the
entries of the other factor. For residual `R = XY - A`, the block gradients are
`R Yᵀ` and `Xᵀ R`. Each slice is continuously differentiable with a globally
Lipschitz gradient, bounded by the Frobenius norm of the corresponding Gram
matrix `YYᵀ` or `XᵀX`.
-/

public section

open Matrix (frobeniusEuclidean)
open scoped Matrix.Norms.Frobenius NNReal

universe u v w

variable {m : Type u} {r : Type v} {n : Type w}
variable [Fintype m] [Fintype r] [Fintype n]

/-- Euclidean coordinates transport a linear map between
real matrix spaces to a continuous linear map. -/
private noncomputable def frobeniusCoordinateMap {p q : Type*} [Fintype p] [Fintype q]
    (T : Matrix m n ℝ →ₗ[ℝ] Matrix p q ℝ) :
    EuclideanSpace ℝ (m × n) →L[ℝ] EuclideanSpace ℝ (p × q) :=
  (frobeniusEuclidean.toLinearEquiv.toLinearMap.comp
    (T.comp frobeniusEuclidean.symm.toLinearEquiv.toLinearMap)).toContinuousLinearMap

/-- The transported map decodes its input and encodes
its output. -/
private lemma frobeniusCoordinateMap_apply {p q : Type*} [Fintype p] [Fintype q]
    (T : Matrix m n ℝ →ₗ[ℝ] Matrix p q ℝ) (z : EuclideanSpace ℝ (m × n)) :
    frobeniusCoordinateMap T z = frobeniusEuclidean (T (frobeniusEuclidean.symm z)) := by
  -- Continuous promotion leaves the composition's pointwise action unchanged.
  rfl

/-- In coordinates the matrix loss after a linear map is
half the squared Euclidean norm of its affine residual. -/
private lemma frobeniusLoss_eq_halfNormSqSub {p q : Type*} [Fintype p] [Fintype q]
    (T : Matrix m n ℝ →ₗ[ℝ] Matrix p q ℝ) (A : Matrix p q ℝ) :
    (fun z ↦ Matrix.frobeniusLoss A (T (frobeniusEuclidean.symm z))) =
      fun z ↦ (1 / 2 : ℝ) * ‖frobeniusCoordinateMap T z - frobeniusEuclidean A‖ ^ 2 := by
  -- The isometry preserves the norm of the residual, irrespective of its sign.
  funext z
  rw [Matrix.frobeniusLoss, frobeniusCoordinateMap_apply, ← map_sub,
    LinearIsometryEquiv.norm_map, norm_sub_rev]

/-- The left slice is a least-squares objective for right
multiplication by the frozen factor. -/
private lemma NMF.leftSlice_eq_halfNormSqSub (A : Matrix m n ℝ) (Y : Matrix r n ℝ) :
    (fun z ↦ loss A (frobeniusEuclidean.symm z) Y) =
      fun z ↦ (1 / 2 : ℝ) *
        ‖frobeniusCoordinateMap (mulRightLinearMap m ℝ Y) z - frobeniusEuclidean A‖ ^ 2 := by
  -- Identify the frozen product with the corresponding linear map.
  exact frobeniusLoss_eq_halfNormSqSub (mulRightLinearMap m ℝ Y) A

/-- The right slice is a least-squares objective for left
multiplication by the frozen factor. -/
private lemma NMF.rightSlice_eq_halfNormSqSub (A : Matrix m n ℝ) (X : Matrix m r ℝ) :
    (fun z ↦ loss A X (frobeniusEuclidean.symm z)) =
      fun z ↦ (1 / 2 : ℝ) *
        ‖frobeniusCoordinateMap (mulLeftLinearMap n ℝ X) z - frobeniusEuclidean A‖ ^ 2 := by
  -- Identify the frozen product with the corresponding linear map.
  exact frobeniusLoss_eq_halfNormSqSub (mulLeftLinearMap n ℝ X) A

/-- The real Frobenius inner product is the trace of a
product with the second matrix transposed. -/
private lemma frobeniusInner_eq_trace (R D : Matrix m n ℝ) :
    inner ℝ (frobeniusEuclidean R) (frobeniusEuclidean D) = Matrix.trace (R * D.transpose) := by
  -- Both pairings sum the products of corresponding entries.
  simp only [PiLp.inner_apply, Matrix.frobeniusEuclidean_apply, Fintype.sum_prod_type,
    Real.inner_apply, Matrix.trace_mul_transpose_eq_sum]

/-- A direction in Euclidean coordinates pairs with a
matrix via the trace of the product with the decoded direction transposed. -/
private lemma frobeniusInner_right_eq_trace (R : Matrix m n ℝ) (v : EuclideanSpace ℝ (m × n)) :
    inner ℝ (frobeniusEuclidean R) v =
      Matrix.trace (R * (frobeniusEuclidean.symm v).transpose) := by
  -- Decode and re-encode the direction to apply the trace formula.
  rw [← frobeniusInner_eq_trace, LinearIsometryEquiv.apply_symm_apply]

/-- Half the squared norm of an affine map is C¹. -/
private lemma contDiff_halfNormSqSub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E →L[ℝ] F) (b : F) :
    ContDiff ℝ 1 (fun z ↦ (1 / 2 : ℝ) * ‖T z - b‖ ^ 2) := by
  -- Squared norm is smooth even at zero, so no nonvanishing condition is needed.
  have residual : ContDiff ℝ 1 (fun z ↦ T z - b) := T.contDiff.sub contDiff_const
  exact contDiff_const.mul (residual.norm_sq ℝ)

/-- For fixed `Y`, the gradient in the left factor is the
Euclidean entry vector of `(X * Y - A) * Y.transpose`. -/
theorem NMF.hasLeftGradient (A : Matrix m n ℝ) (Y : Matrix r n ℝ)
    (entries : EuclideanSpace ℝ (m × r)) :
    HasGradientAt (fun point ↦ loss A (frobeniusEuclidean.symm point) Y)
      (frobeniusEuclidean (leftGradient A (frobeniusEuclidean.symm entries) Y)) entries := by
  -- Apply the least-squares formula and move the frozen right factor across the pairing.
  rw [leftSlice_eq_halfNormSqSub]
  let T := frobeniusCoordinateMap (mulRightLinearMap m ℝ Y)
  have adjoint_eq :
      T.adjoint (T entries - frobeniusEuclidean A) =
        frobeniusEuclidean (leftGradient A (frobeniusEuclidean.symm entries) Y) := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [T, frobeniusCoordinateMap_apply, mulRightLinearMap_apply, ← map_sub,
      leftGradient, frobeniusInner_right_eq_trace, LinearIsometryEquiv.symm_apply_apply,
      Matrix.transpose_mul, ← Matrix.mul_assoc]
  simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, adjoint_eq] using
    T.hasGradientAt_const_mul_norm_sub_sq (1 / 2) (frobeniusEuclidean A) entries

/-- For fixed `X`, the gradient in the right factor is the
Euclidean entry vector of `X.transpose * (X * Y - A)`. -/
theorem NMF.hasRightGradient (A : Matrix m n ℝ) (X : Matrix m r ℝ)
    (entries : EuclideanSpace ℝ (r × n)) :
    HasGradientAt (fun point ↦ loss A X (frobeniusEuclidean.symm point))
      (frobeniusEuclidean (rightGradient A X (frobeniusEuclidean.symm entries))) entries := by
  -- Cyclicity of the trace moves the transposed left factor to the gradient side.
  rw [rightSlice_eq_halfNormSqSub]
  let T := frobeniusCoordinateMap (mulLeftLinearMap n ℝ X)
  have adjoint_eq :
      T.adjoint (T entries - frobeniusEuclidean A) =
        frobeniusEuclidean (rightGradient A X (frobeniusEuclidean.symm entries)) := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [T, frobeniusCoordinateMap_apply, mulLeftLinearMap_apply, ← map_sub,
      rightGradient, frobeniusInner_right_eq_trace, LinearIsometryEquiv.symm_apply_apply,
      Matrix.transpose_mul, Matrix.mul_assoc]
    exact Matrix.trace_mul_cycle' (X * frobeniusEuclidean.symm entries - A)
      (frobeniusEuclidean.symm v).transpose X.transpose
  simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, adjoint_eq] using
    T.hasGradientAt_const_mul_norm_sub_sq (1 / 2) (frobeniusEuclidean A) entries

/-- Each slice in the left factor is C¹ with globally Lipschitz
gradient of modulus `‖Y * Y.transpose‖₊` in the Frobenius norm. -/
theorem NMF.leftSliceLipschitzGradient (A : Matrix m n ℝ) :
    ReasLib.SliceHasLipschitzGradient
      (fun (Y : Matrix r n ℝ) point ↦ loss A (frobeniusEuclidean.symm point) Y)
      (fun Y ↦ ‖Y * Y.transpose‖₊) := by
  refine (ReasLib.sliceHasLipschitzGradient_iff _ _).2 fun Y ↦ ⟨?_, ?_⟩
  · -- The frozen slice is smooth by its affine residual representation.
    rw [leftSlice_eq_halfNormSqSub]
    exact contDiff_halfNormSqSub _ _
  · -- Subtracting the gradients cancels the data and leaves one Gram-matrix product.
    intro z₁ z₂
    rw [(hasLeftGradient A Y z₁).gradient, (hasLeftGradient A Y z₂).gradient,
      ← map_sub, LinearIsometryEquiv.norm_map,
      ← (frobeniusEuclidean.symm).norm_map (z₁ - z₂), map_sub]
    simp only [leftGradient, ← Matrix.sub_mul, sub_sub_sub_cancel_right, Matrix.mul_assoc]
    exact (Matrix.frobenius_norm_mul _ _).trans_eq (mul_comm _ _)

/-- Each slice in the right factor is C¹ with globally Lipschitz
gradient of modulus `‖X.transpose * X‖₊` in the Frobenius norm. -/
theorem NMF.rightSliceLipschitzGradient (A : Matrix m n ℝ) :
    ReasLib.SliceHasLipschitzGradient
      (fun (X : Matrix m r ℝ) point ↦ loss A X (frobeniusEuclidean.symm point))
      (fun X ↦ ‖X.transpose * X‖₊) := by
  refine (ReasLib.sliceHasLipschitzGradient_iff _ _).2 fun X ↦ ⟨?_, ?_⟩
  · -- The frozen slice is smooth by its affine residual representation.
    rw [rightSlice_eq_halfNormSqSub]
    exact contDiff_halfNormSqSub _ _
  · -- The remaining difference is left multiplication by the Gram matrix.
    intro z₁ z₂
    rw [(hasRightGradient A X z₁).gradient, (hasRightGradient A X z₂).gradient,
      ← map_sub, LinearIsometryEquiv.norm_map,
      ← (frobeniusEuclidean.symm).norm_map (z₁ - z₂), map_sub]
    simp only [rightGradient, ← Matrix.mul_sub, sub_sub_sub_cancel_right, ← Matrix.mul_assoc]
    exact Matrix.frobenius_norm_mul _ _
