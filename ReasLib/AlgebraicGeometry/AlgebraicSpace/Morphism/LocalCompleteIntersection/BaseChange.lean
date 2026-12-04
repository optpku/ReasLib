/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocalCompleteIntersection
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalCompleteIntersection.BaseChange

/-!
# Base-change imports for local complete intersection morphisms

This module gathers pullback and morphism-property infrastructure with flatness
and the étale-local treatment of local complete intersection morphisms of algebraic
spaces. It also re-exports the scheme-side module for base change of local complete
intersection morphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsLocalCompleteIntersection

end AlgebraicGeometry.AlgebraicSpace.IsLocalCompleteIntersection
