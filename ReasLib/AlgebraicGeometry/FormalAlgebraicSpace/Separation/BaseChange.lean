/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Separation

/-!
# Base change of separation conditions for morphisms of presheaves over a scheme

Separated and quasi-separated morphisms of presheaves over a scheme are stable
under arbitrary base change, in particular for morphisms of formal algebraic
spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
  CategoryTheory.MorphismProperty

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

namespace Separated

end Separated

namespace QuasiSeparated

end QuasiSeparated

end AlgebraicGeometry.FormalAlgebraicSpace
