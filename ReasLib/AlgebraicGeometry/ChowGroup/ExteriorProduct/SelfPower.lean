/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.ExteriorProduct
public import ReasLib.AlgebraicGeometry.ChowGroup.Pushforward
public import ReasLib.AlgebraicGeometry.ChowGroup.RationalPoint
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative
public import ReasLib.AlgebraicGeometry.Scheme.OverField.TensorPower
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Self exterior powers of degree-zero Chow classes

This module iterates the Chow exterior product of a degree-zero class along cartesian-monoidal
tensor powers of a scheme over a field.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

end AlgebraicGeometry.ChowGroup
