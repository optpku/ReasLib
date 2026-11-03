/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.SchemeTheoreticImage
public import stacks_project.Chap100.Lemma_100_9_10_Substack

/-!
# Scheme-theoretic images of morphisms of algebraic stacks

A strictly full closed immersion `ι : Z ⟶ Y` is a scheme-theoretic image of
`f : X ⟶ Y` via `toImage : X ⟶ Z` when `f` factors through `ι` and `ι` is
least among strictly full closed immersions with that property, compared by
2-isomorphism over `Y`. Existence of such a factorization is postponed; there
is no chosen image carrier.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Bicategory
open CategoryTheory.FiberedCategoryOver.Groupoids
open AlgebraicGeometry.Groupoids.Hom
open scoped Bicategory

namespace AlgebraicGeometry.AlgebraicStack

namespace IsSchemeTheoreticImage

end IsSchemeTheoreticImage

end AlgebraicGeometry.AlgebraicStack
