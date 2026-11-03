/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GeneralLinear.UpperTriangular
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Action

/-!
# The inverse-right action of the upper-triangular subgroup on `GL₂`

This file constructs the action groupoid presenting right upper-triangular cosets in `GL₂`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped AlgebraicGeometry CategoryTheory.MonObj MonoidalLeftAction

noncomputable section

universe u

namespace AlgebraicGeometry.GLTwo.UpperTriangular

end AlgebraicGeometry.GLTwo.UpperTriangular
