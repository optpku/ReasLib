/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.FieldTheory.GeometricRegularity

/-!
# Essentially Finite Type Tests for Geometric Regularity

This leaf gives the field-extension criterion for geometric regularity.  It is
owned by `Algebra.IsGeometricallyRegular`, rather than by the first chapter
that uses the criterion.

@stack 0381
-/

@[expose] public section

open scoped TensorProduct

namespace Algebra.IsGeometricallyRegular

universe u v

end Algebra.IsGeometricallyRegular
