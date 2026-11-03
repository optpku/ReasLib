/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ClosedImmersion.Complement

/-!
# Formal glueing of algebraic spaces

The category `Spaces(Y → X, Z)` of diagrams `U' ← V' → Y'` with both squares
cartesian is the categorical pullback of `Over.pullback` along `f|_V : V ⟶ U`
and along `j' : V ⟶ Y`. The canonical functor `Spaces/X ⥤ Spaces(Y → X, Z)`
sends `X' ⟶ X` to `U ×_X X' ← V ×_X X' → Y ×_X X'`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FormalGlueing

end AlgebraicGeometry.AlgebraicSpace.FormalGlueing
