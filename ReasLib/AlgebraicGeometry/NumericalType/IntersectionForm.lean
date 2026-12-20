/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import ReasLib.AlgebraicGeometry.NumericalType

/-!
# The bilinear form of a numerical type

`NumericalType.intersectionForm` interprets the intersection matrix as an
integral bilinear form on vectors indexed by the components. Its value on
the two coordinate vectors at indices `i` and `j` is the corresponding
intersection number.
-/

@[expose] public section

namespace NumericalType

/-- The integral bilinear form represented by a numerical type's intersection matrix. -/
public def intersectionForm (T : NumericalType) :
    LinearMap.BilinForm ℤ (Fin T.n → ℤ) :=
  Matrix.toBilin' T.intersection

end NumericalType
