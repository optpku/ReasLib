/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import ReasLib.AlgebraicGeometry.NumericalType.Picard
public import ReasLib.LinearAlgebra.Quotient.Map

@[expose] public section

namespace NumericalType

/-- The integral endomorphism presented by the intersection matrix of a numerical type. -/
public def intersectionMap (T : NumericalType) :
    (Fin T.n → ℤ) →ₗ[ℤ] (Fin T.n → ℤ) :=
  Matrix.toLin' T.intersection

/-- The cokernel of the intersection matrix of a numerical type. -/
@[reducible] public def IntersectionCokernel (T : NumericalType) : Type :=
  (Fin T.n → ℤ) ⧸ LinearMap.range T.intersectionMap

/-- The canonical map from integral coordinate vectors to the intersection cokernel. -/
public def toIntersectionCokernel (T : NumericalType) :
    (Fin T.n → ℤ) →ₗ[ℤ] T.IntersectionCokernel :=
  (LinearMap.range T.intersectionMap).mkQ

/-- The diagonal endomorphism multiplying each coordinate by its weight. -/
public def weightMap (T : NumericalType) :
    (Fin T.n → ℤ) →ₗ[ℤ] (Fin T.n → ℤ) :=
  Matrix.toLin' (Matrix.diagonal fun i ↦ (T.weight i : ℤ))

end NumericalType
