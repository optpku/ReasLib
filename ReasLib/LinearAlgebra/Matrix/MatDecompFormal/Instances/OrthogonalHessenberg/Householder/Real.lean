/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Real
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Householder

/-!
# Real Householder Orthogonal Hessenberg Step

This file instantiates the boundary-column Hessenberg descent template with the
real Householder step already used by the QR development.  We apply that step to
a matrix whose active head column is exactly the protected boundary column.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

/-- Matrix whose head column is the active boundary column. -/
noncomputable def householderRealBoundaryColumnMatrix
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℝ) :
    Matrix x_sub.1.ι x_sub.1.ι ℝ :=
  fun i j =>
    if j = @headElem x_sub.1.ι _ _ (posHessenbergBoundaryUniverse_nonempty x_sub)
    then x_sub.1.c i () else 0

/-- The left Householder transform that clears the boundary column. -/
noncomputable def householderRealBoundarySweepH
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℝ) :
    Matrix x_sub.1.ι x_sub.1.ι ℝ := by
  classical
  let hne := posHessenbergBoundaryUniverse_nonempty x_sub
  by_cases hready : @QRReady x_sub.1.ι _ _ hne ℝ _ (householderRealBoundaryColumnMatrix x_sub)
  · exact 1
  · exact @qrHeadOrthogonalStep x_sub.1.ι _ _ _ hne
      (householderRealBoundaryColumnMatrix x_sub) hready

/-- Boundary-step factor.  The boundary template uses `Qᵀ * c`, while the QR
Householder step proves `H * c` is ready, so we set `Q = Hᵀ`. -/
noncomputable def householderRealBoundaryStepQ
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℝ) :
    Matrix x_sub.1.ι x_sub.1.ι ℝ :=
  (householderRealBoundarySweepH x_sub)ᵀ

/-- The transpose of the real Householder boundary sweep is orthogonal. -/
theorem householder_real_boundary_step_orthogonal
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℝ) :
    IsOrthogonalMatrix (householderRealBoundaryStepQ x_sub) := by
  classical
  let hne := posHessenbergBoundaryUniverse_nonempty x_sub
  by_cases hready : @QRReady x_sub.1.ι _ _ hne ℝ _ (householderRealBoundaryColumnMatrix x_sub)
  · simp [householderRealBoundaryStepQ, householderRealBoundarySweepH, hready,
      isOrthogonalMatrix_one]
  · simpa [householderRealBoundaryStepQ, householderRealBoundarySweepH, hready] using
      isOrthogonalMatrix_transpose
        (@qrHeadOrthogonalStep_isOrthogonal x_sub.1.ι _ _ _ hne
          (householderRealBoundaryColumnMatrix x_sub) hready)

/-- Left multiplication by the real Householder boundary sweep makes the square
boundary-column embedding ready for QR descent. -/
lemma householderRealBoundarySweep_ready
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℝ) :
    @QRReady x_sub.1.ι _ _ (posHessenbergBoundaryUniverse_nonempty x_sub) ℝ _
      (householderRealBoundarySweepH x_sub * householderRealBoundaryColumnMatrix x_sub) := by
  classical
  let hne := posHessenbergBoundaryUniverse_nonempty x_sub
  by_cases hready : @QRReady x_sub.1.ι _ _ hne ℝ _ (householderRealBoundaryColumnMatrix x_sub)
  · simp [householderRealBoundarySweepH, hready]
  · simpa [householderRealBoundarySweepH, hready] using
      @qrHeadOrthogonalStep_spec x_sub.1.ι _ _ _ hne
        (householderRealBoundaryColumnMatrix x_sub) hready

/-- In the swept square embedding, the least-index column vanishes at every row
other than the least-index row. -/
lemma householderRealBoundarySweep_column_zero
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℝ)
    (i : x_sub.1.ι)
    (hi : i ≠ @headElem x_sub.1.ι _ _ (posHessenbergBoundaryUniverse_nonempty x_sub)) :
    (householderRealBoundarySweepH x_sub * householderRealBoundaryColumnMatrix x_sub)
        i (@headElem x_sub.1.ι _ _ (posHessenbergBoundaryUniverse_nonempty x_sub)) = 0 := by
  let hne := posHessenbergBoundaryUniverse_nonempty x_sub
  exact (@qrReady_iff x_sub.1.ι _ _ hne ℝ _
    (householderRealBoundarySweepH x_sub * householderRealBoundaryColumnMatrix x_sub)).mp
    (householderRealBoundarySweep_ready x_sub) ⟨i, hi⟩

/-- The real Householder sweep clears the protected boundary column at every row
other than the least-index row. -/
lemma householderRealBoundarySweep_mul_column_zero
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℝ)
    (i : x_sub.1.ι)
    (hi : i ≠ @headElem x_sub.1.ι _ _ (posHessenbergBoundaryUniverse_nonempty x_sub)) :
    (householderRealBoundarySweepH x_sub * x_sub.1.c) i () = 0 := by
  classical
  have hentry := householderRealBoundarySweep_column_zero x_sub i hi
  simpa [Matrix.mul_apply, householderRealBoundaryColumnMatrix] using hentry

/-- The real Householder boundary similarity makes the protected column ready
for Hessenberg descent. -/
theorem householder_real_boundary_step_ready
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℝ) :
    HessenbergBoundaryReady
      (orthogonalHessenbergBoundarySimilarityObject
        (x_sub : HessenbergBoundaryUniverse.{u} ℝ)
        (householderRealBoundaryStepQ x_sub)) := by
  classical
  intro _hne i hi
  simpa [orthogonalHessenbergBoundarySimilarityObject, householderRealBoundaryStepQ] using
    householderRealBoundarySweep_mul_column_zero x_sub i hi

/-- Real orthogonal Householder boundary-step oracle. -/
noncomputable def householderOrthogonalBoundaryStepOracle :
    OrthogonalHessenbergBoundaryStepOracle.{u} where
  Q := householderRealBoundaryStepQ
  orthogonal_Q := householder_real_boundary_step_orthogonal
  ready := householder_real_boundary_step_ready

/-- Real orthogonal Hessenberg reduction via Householder reflections. -/
theorem exists_orthogonal_hessenberg_reduction_householder
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) :
    HasOrthogonalHessenberg A :=
  exists_orthogonal_hessenberg_reduction_of_oracle
    householderOrthogonalBoundaryStepOracle A

end MatDecompFormal.Instances
