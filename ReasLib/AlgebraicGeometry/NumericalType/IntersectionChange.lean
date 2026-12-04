/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType

/-!
# Numerical type data

This module re-exports `NumericalType`, which packages component multiplicities,
weights and genera with a symmetric integral intersection matrix. Off-diagonal
intersections are nonnegative and connect the components, and the matrix
annihilates the multiplicity vector.
-/

@[expose] public section

open scoped BigOperators

namespace NumericalType

end NumericalType
