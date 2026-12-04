/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType
public import ReasLib.AlgebraicGeometry.NumericalType.MinusOneIndex
public import ReasLib.AlgebraicGeometry.NumericalType.Genus
public import Mathlib.Algebra.Ring.Int.Parity

/-!
# Numerical types and contraction data

This module re-exports numerical types with their multiplicities, weights,
component genera, and intersection matrices. It also provides the genus formula,
integer parity, and the predicate for a `(-1)`-index, where the component genus is
zero and the self-intersection equals the negative of the weight.
-/

@[expose] public section

namespace NumericalType

end NumericalType

end
