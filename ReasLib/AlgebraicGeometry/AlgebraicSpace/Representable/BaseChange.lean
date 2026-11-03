/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Representable.Property

/-!
# Base change of transferred morphism properties of algebraic spaces

If a morphism property of algebraic spaces is stable under base change, then
so is its transfer to morphisms of presheaves representable by algebraic
spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace relativeAlgebraicSpaces

end relativeAlgebraicSpaces

end AlgebraicGeometry.AlgebraicSpace
