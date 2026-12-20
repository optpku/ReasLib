/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Details

/-!
# Orthogonal/Unitary Hessenberg Strategy

The hard numerical step is isolated as a unitary boundary step oracle.  It is
the unitary analogue of `HessenbergBoundaryStepOracle`: the matrix update is
`Qᴴ * A * Q`, and the boundary column is updated by `Qᴴ`.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

/-- The boundary update keeps the index data and replaces the matrix by
`Qᴴ * x.A * Q` and the protected column by `Qᴴ * x.c` for any square matrix `Q`. -/
noncomputable def unitaryHessenbergBoundarySimilarityObject
    (x : HessenbergBoundaryUniverse.{u} ℂ)
    (Q : Matrix x.ι x.ι ℂ) : HessenbergBoundaryUniverse.{u} ℂ :=
  hessenbergBoundarySimilarityObject x Q Qᴴ

/-- For every positive-dimensional complex Hessenberg boundary object, a unitary
boundary step oracle supplies a unitary matrix `Q` on the same index type such
that the updated protected column vanishes away from the least index. -/
structure UnitaryHessenbergBoundaryStepOracle where
  Q :
    ∀ x_sub : PosHessenbergBoundaryUniverse ℂ,
      Matrix x_sub.1.ι x_sub.1.ι ℂ
  unitary_Q :
    ∀ x_sub : PosHessenbergBoundaryUniverse ℂ,
      IsUnitaryMatrix (Q x_sub)
  ready :
    ∀ x_sub : PosHessenbergBoundaryUniverse ℂ,
      HessenbergBoundaryReady
        (unitaryHessenbergBoundarySimilarityObject
          (x_sub : HessenbergBoundaryUniverse.{u} ℂ) (Q x_sub))

/-- A unitary boundary oracle gives an invertible Hessenberg boundary oracle
with forward matrix `Q` and two-sided inverse `Qᴴ` at each step. -/
noncomputable def hessenbergBoundaryStepOracleOfUnitary
    (oracle : UnitaryHessenbergBoundaryStepOracle.{u}) :
    HessenbergBoundaryStepOracle.{u, 0} ℂ where
  P := fun x_sub => oracle.Q x_sub
  Pinv := fun x_sub => (oracle.Q x_sub)ᴴ
  inverse_P := fun x_sub => hasMatrixInverse_of_isUnitaryMatrix (oracle.unitary_Q x_sub)
  ready := oracle.ready

end MatDecompFormal.Instances
