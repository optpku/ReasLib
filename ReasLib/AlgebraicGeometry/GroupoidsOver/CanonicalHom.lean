/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Fiber
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic

/-!
# Inverse comparisons in fibrewise categorical pullbacks

A switched comparison triple `(b, a, α)` stores an isomorphism from the image
of `b` to the image of `a`. Its inverse is a morphism from the image of `a`
to the image of `b`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory CategoricalPullback

noncomputable section

universe u

namespace AlgebraicGeometry

variable {S : Scheme.{u}} {X U : GroupoidsOver S} (f : U ⟶ X) {T : Over S}

end AlgebraicGeometry
