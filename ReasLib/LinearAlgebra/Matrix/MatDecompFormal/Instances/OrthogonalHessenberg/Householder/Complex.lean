/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Concrete
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.QR.Details
import ReasLib.LinearAlgebra.Matrix.Householder.Complex

/-!
# Complex Householder Unitary Hessenberg Step

This file instantiates the unitary boundary-column Hessenberg descent with a
phase-adjusted complex Householder reflection.  The one-step matrix is the
standard-basis matrix of the reflection in `(ℂ ∙ (x - w))ᗮ`, where `w` is the
phase-adjusted multiple of the head standard basis vector.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open EuclideanSpace
open MatDecompFormal.Framework

/-- A matrix in the least-coordinate complex Householder family has as its columns
the reflected standard basis for some phase-aligned input vector. -/
def IsComplexHouseholderMatrix
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [hne : Nonempty ι]
    (Q : Matrix ι ι ℂ) : Prop :=
  ∃ x : EuclideanSpace ℂ ι,
    Q = matrixOfOrthonormalBasis (householderBasis headElem x)

/-- Every least-coordinate complex Householder matrix is unitary. -/
theorem isUnitaryMatrix_of_isComplexHouseholderMatrix
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {Q : Matrix ι ι ℂ} :
    IsComplexHouseholderMatrix Q → IsUnitaryMatrix Q := by
  intro hQ
  rcases hQ with ⟨x, rfl⟩
  exact matrixOfOrthonormalBasis_unitary (householderBasis headElem x)

private noncomputable def householderBoundaryHead
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ) : x_sub.1.ι :=
  @headElem _ _ _ (posHessenbergBoundaryUniverse_nonempty x_sub)

/-- The boundary factor has the reflected basis of the protected column as its columns,
with the least index as the reflection's target coordinate. -/
noncomputable def householderBoundaryStepQ
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ) :
    Matrix x_sub.1.ι x_sub.1.ι ℂ :=
  matrixOfOrthonormalBasis
    (householderBasis (householderBoundaryHead x_sub) (boundaryColumnVec x_sub.1.c))

/-- The complex Householder boundary factor is unitary at every positive boundary input. -/
theorem householder_boundary_step_unitary
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ) :
    IsUnitaryMatrix (householderBoundaryStepQ x_sub) :=
  matrixOfOrthonormalBasis_unitary
    (householderBasis (householderBoundaryHead x_sub) (boundaryColumnVec x_sub.1.c))

/-- The protected column witnesses membership of the boundary factor in the
least-coordinate complex Householder family. -/
theorem householderBoundaryStepQ_isComplexHouseholderMatrix
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ) :
    IsComplexHouseholderMatrix (hne := posHessenbergBoundaryUniverse_nonempty x_sub)
      (householderBoundaryStepQ x_sub) :=
  ⟨boundaryColumnVec x_sub.1.c, rfl⟩

/-- The factor at each positive boundary input is a singleton product of complex Householder matrices. -/
theorem householderBoundaryStepQ_isProductOfComplexHouseholderMatrix
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ) :
    IsProductOf
      (IsComplexHouseholderMatrix (hne := posHessenbergBoundaryUniverse_nonempty x_sub))
      (householderBoundaryStepQ x_sub) := by
  refine ⟨[householderBoundaryStepQ x_sub], ?_, ?_⟩
  · intro M hM
    have hM' : M = householderBoundaryStepQ x_sub := by
      simpa using hM
    subst M
    exact householderBoundaryStepQ_isComplexHouseholderMatrix x_sub
  · simp [matrixProduct]

/-- The unitary similarity using the Householder boundary factor clears the protected
column away from the least index. -/
theorem householder_boundary_step_ready
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ) :
    HessenbergBoundaryReady
      (unitaryHessenbergBoundarySimilarityObject
        (x_sub : HessenbergBoundaryUniverse.{u} ℂ)
        (householderBoundaryStepQ x_sub)) := by
  intro _hne i hi
  let x : EuclideanSpace ℂ x_sub.1.ι := boundaryColumnVec x_sub.1.c
  have hmul := congrFun (householderBasis_conjTranspose_mulVec (householderBoundaryHead x_sub) x) i
  exact hmul.trans (householderTarget_apply_of_ne x hi)

/-- The complex Householder boundary oracle supplies a unitary factor and clears
the protected column away from the least index at every positive boundary input. -/
noncomputable def householderUnitaryBoundaryStepOracle :
    UnitaryHessenbergBoundaryStepOracle.{u} where
  Q := householderBoundaryStepQ
  unitary_Q := householder_boundary_step_unitary
  ready := householder_boundary_step_ready

/-- Every complex square matrix indexed by a finite linear order has a unitary
Hessenberg decomposition obtained using the Householder boundary oracle. -/
theorem exists_unitary_hessenberg_reduction_householder
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) :
    HasUnitaryHessenberg A :=
  exists_unitary_hessenberg_reduction householderUnitaryBoundaryStepOracle A

/-- A unitary Hessenberg decomposition of `A` together with a concrete Householder
product factorization for the step matrix at every positive boundary input. -/
structure ComplexHouseholderHessenbergStepTrace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) : Prop where
  decomposition : HasUnitaryHessenberg A
  boundaryStepProduct :
    ∀ x_sub : PosHessenbergBoundaryUniverse.{u} ℂ,
      IsProductOf
        (IsComplexHouseholderMatrix (hne := posHessenbergBoundaryUniverse_nonempty x_sub))
        (householderBoundaryStepQ x_sub)

/--
Certifies a unitary Hessenberg decomposition of `A` and a factorization of
the boundary step matrix into complex Householder matrices for every
positive-dimensional complex Hessenberg boundary input.
-/
def exists_unitary_hessenberg_reduction_householder_with_boundary_step_trace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) :
    ComplexHouseholderHessenbergStepTrace A := by
  exact
    { decomposition := exists_unitary_hessenberg_reduction_householder A
      boundaryStepProduct := fun x_sub =>
        householderBoundaryStepQ_isProductOfComplexHouseholderMatrix x_sub }

/-- The witness tagged `"complex-householder-boundary"` records the final
unitary Hessenberg factorization of `A` obtained from the Householder boundary oracle. -/
theorem exists_unitary_hessenberg_reduction_householder_with_witness_trace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) :
    UnitaryHessenbergTrace "complex-householder-boundary" A :=
  witnessData_of_hasUnitaryHessenberg
    "complex-householder-boundary"
    (exists_unitary_hessenberg_reduction_householder_with_boundary_step_trace A).decomposition

end MatDecompFormal.Instances
