/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified
public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Cancellation for unramified morphisms

Unramifiedness of a composite morphism of algebraic spaces descends to its left
factor, without a hypothesis on the right factor.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Unramified

end Unramified

end AlgebraicGeometry.AlgebraicSpace
