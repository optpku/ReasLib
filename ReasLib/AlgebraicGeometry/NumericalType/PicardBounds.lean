/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import ReasLib.AlgebraicGeometry.NumericalType.InvariantBounds
public import ReasLib.AlgebraicGeometry.NumericalType.Picard

/-!
# Picard groups and numerical invariants

This module re-exports the Picard group of a numerical type, presented as the
cokernel of the intersection matrix with each row divided by its weight.
It also re-exports module torsion and tools for the genus, minimality and
intersection configurations of numerical types.
-/

@[expose] public section

namespace NumericalType

end NumericalType
