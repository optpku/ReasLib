/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf

/-!
# Functoriality of restriction of scalars in the source

A morphism `h : X' ⟶ X` of algebraic spaces induces a morphism
`restrictionOfScalars (h ≫ f) g ⟶ restrictionOfScalars f g` by postcomposition
on lifts, together with the associated sheaf and groupoid-fibration maps.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TypeCat
open FiberedCategoryOver
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars

namespace Pair

end Pair

end AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars
