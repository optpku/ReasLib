/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType.Minimality
public import ReasLib.AlgebraicGeometry.NumericalType.SpecialFiber

/-!
# Minimal numerical types and special fibers

This module re-exports minimality for numerical types, which excludes indices
of genus zero whose self-intersection is the negative of their weight. It also
brings together special-fiber components, their intersection properties, and
the genus formula in the setting of models over a discrete valuation ring.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators

noncomputable section

universe u

namespace NumericalType.ModelCounterexample

end NumericalType.ModelCounterexample

namespace NumericalType

end NumericalType
