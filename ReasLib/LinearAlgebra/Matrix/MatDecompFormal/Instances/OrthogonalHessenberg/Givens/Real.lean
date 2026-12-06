/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Real
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Givens

/-!
# Real Givens Orthogonal Hessenberg Step

This file instantiates the boundary-column Hessenberg descent template with
the real Givens sweep from the QR development.  The sweep acts on a matrix whose
active head column is the protected boundary column.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

private noncomputable abbrev boundaryHead (x_sub : PosHessenbergBoundaryUniverse.{u} ℝ) :
    x_sub.1.ι :=
  @headElem x_sub.1.ι _ _ (posHessenbergBoundaryUniverse_nonempty x_sub)

/-- Matrix whose head column is the active boundary column. -/
noncomputable def givensRealBoundaryColumnMatrix
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℝ) :
    Matrix x_sub.1.ι x_sub.1.ι ℝ :=
  fun i j => if j = boundaryHead x_sub then x_sub.1.c i () else 0

/-- Givens sweep matrix that sends the boundary column to head-axis form. -/
noncomputable def givensRealBoundarySweepH
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℝ) :
    Matrix x_sub.1.ι x_sub.1.ι ℝ :=
  @qrGivensSweepQ x_sub.1.ι _ _ _ (posHessenbergBoundaryUniverse_nonempty x_sub)
    (@qrGivensTailList x_sub.1.ι _ _ _ (posHessenbergBoundaryUniverse_nonempty x_sub))
    (givensRealBoundaryColumnMatrix x_sub)

/-- Boundary-step factor.  The boundary template uses `Qᵀ * c`, while the QR
Givens sweep proves `H * c` is ready, so we set `Q = Hᵀ`. -/
noncomputable def givensRealBoundaryStepQ
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℝ) :
    Matrix x_sub.1.ι x_sub.1.ι ℝ :=
  (givensRealBoundarySweepH x_sub)ᵀ

/-- The transpose of the real Givens boundary sweep is orthogonal. -/
theorem givens_real_boundary_step_orthogonal
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℝ) :
    IsOrthogonalMatrix (givensRealBoundaryStepQ x_sub) := by
  let h := posHessenbergBoundaryUniverse_nonempty x_sub
  exact isOrthogonalMatrix_transpose
    (@isOrthogonalMatrix_qrGivensSweepQ x_sub.1.ι _ _ _ h
      (@qrGivensTailList x_sub.1.ι _ _ _ h)
      (givensRealBoundaryColumnMatrix x_sub))

/-- The full real Givens sweep makes the padded boundary-column matrix ready for QR descent. -/
lemma givensRealBoundarySweep_ready
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℝ) :
    @QRReady x_sub.1.ι _ _ (posHessenbergBoundaryUniverse_nonempty x_sub) ℝ _
      (givensRealBoundarySweepH x_sub * givensRealBoundaryColumnMatrix x_sub) :=
  @qrGivensSweep_ready x_sub.1.ι _ _ _ (posHessenbergBoundaryUniverse_nonempty x_sub)
    (givensRealBoundaryColumnMatrix x_sub)

/-- After the real Givens sweep, the least-index column of the padded matrix vanishes
at every row other than the least index. -/
lemma givensRealBoundarySweep_column_zero
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℝ)
    (i : x_sub.1.ι)
    (hi : i ≠ boundaryHead x_sub) :
    (givensRealBoundarySweepH x_sub * givensRealBoundaryColumnMatrix x_sub)
        i (boundaryHead x_sub) = 0 :=
  (@qrReady_iff x_sub.1.ι _ _ (posHessenbergBoundaryUniverse_nonempty x_sub) ℝ _
    (givensRealBoundarySweepH x_sub * givensRealBoundaryColumnMatrix x_sub)).mp
      (givensRealBoundarySweep_ready x_sub) ⟨i, hi⟩

/-- The real Givens sweep sends the protected column to a column supported at the least index. -/
lemma givensRealBoundarySweep_mul_column_zero
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℝ)
    (i : x_sub.1.ι)
    (hi : i ≠ boundaryHead x_sub) :
    (givensRealBoundarySweepH x_sub * x_sub.1.c) i () = 0 := by
  classical
  have hentry := givensRealBoundarySweep_column_zero x_sub i hi
  simpa [Matrix.mul_apply, givensRealBoundaryColumnMatrix] using hentry

/-- Similarity by the real Givens boundary-step factor leaves the protected column zero
away from the least index, as required for Hessenberg descent. -/
theorem givens_real_boundary_step_ready
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℝ) :
    HessenbergBoundaryReady
      (orthogonalHessenbergBoundarySimilarityObject
        (x_sub : HessenbergBoundaryUniverse.{u} ℝ)
        (givensRealBoundaryStepQ x_sub)) := by
  classical
  intro _hne i hi
  simpa [orthogonalHessenbergBoundarySimilarityObject, givensRealBoundaryStepQ] using
    givensRealBoundarySweep_mul_column_zero x_sub i hi

/-- The real Givens boundary-step oracle supplies the transposed sweep factor,
its orthogonality, and readiness of the transformed protected column. -/
noncomputable def givensOrthogonalBoundaryStepOracle :
    OrthogonalHessenbergBoundaryStepOracle.{u} where
  Q := givensRealBoundaryStepQ
  orthogonal_Q := givens_real_boundary_step_orthogonal
  ready := givens_real_boundary_step_ready

/-- Every finite real square matrix with linearly ordered indices admits an orthogonal
Hessenberg reduction via Givens rotations. -/
theorem exists_orthogonal_hessenberg_reduction_givens
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) :
    HasOrthogonalHessenberg A :=
  exists_orthogonal_hessenberg_reduction_of_oracle
    givensOrthogonalBoundaryStepOracle A

end MatDecompFormal.Instances
