/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FormallyUnramified

/-!
# Formal unramifiedness and pullbacks of morphisms

This module re-exports formal unramifiedness for morphisms of algebraic spaces,
expressed on their functors of points. It also re-exports Mathlib's pullback
infrastructure and its API for morphism properties under base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FormallyUnramified

end AlgebraicGeometry.AlgebraicSpace.FormallyUnramified
