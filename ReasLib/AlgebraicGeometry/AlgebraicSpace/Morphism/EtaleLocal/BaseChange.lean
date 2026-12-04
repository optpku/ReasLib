/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocal

/-!
# Base change and étale-local morphism properties

This module re-exports categorical pullbacks and the theory of morphism
properties stable under base change, including the construction that requires
a property to hold after every base change. It also re-exports the lifts of
étale-local properties of scheme morphisms to morphisms of algebraic spaces,
both on the source and target together and on the target alone.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
  CategoryTheory.MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
